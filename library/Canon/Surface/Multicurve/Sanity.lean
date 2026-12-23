/-
Tests for the notions of `Canon.Surface.Multicurve`.
-/
import Canon.Surface.Multicurve
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.RoundCircles
import Canon.Lemmas.SurfaceDiagram.Multicurve

/-!
# Tests for multicurves, isotopy and isotopy classes of multicurves

The examples live in the complex plane `ℂ`, the punctured plane `{z : ℂ // z ≠ 0}`, the torus
`Circle × Circle`, the annulus `Circle × [0, ∞)` and the real line.  The proofs are in
`Canon.Lemmas.Surface.Curve`; those resting on the Schoenflies theorem, among them the
classification of the multicurves of the punctured plane, are in
`Canon.Lemmas.Surface.CurveSchoenflies`, and the isotopies of round circles are in
`Canon.Lemmas.Surface.RoundCircles`.  The comparison with the multicurve diagrams
`Skein.SurfaceDiagram.IsMulticurve` is in `Canon.Lemmas.SurfaceDiagram.Multicurve`.
-/

namespace Surface.MulticurveSanity

open Topology Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ## Multicurves -/

/-- The empty set is a multicurve. -/
theorem isMulticurve_empty : IsMulticurve (∅ : Set X) :=
  Surface.isMulticurve_empty

/-- A single simple closed curve that does not bound a disc is a multicurve. -/
theorem isMulticurve_of_isSimpleClosedCurve {C : Set X} (h : IsSimpleClosedCurve C)
    (hC : ¬ BoundsDisk C) : IsMulticurve C :=
  Surface.IsSimpleClosedCurve.isMulticurve h hC

/-- A single simple closed curve that is not contractible is a multicurve. -/
theorem isMulticurve_of_not_isContractibleCurve {C : Set X} (h : IsSimpleClosedCurve C)
    (hC : ¬ IsContractibleCurve C) : IsMulticurve C :=
  Surface.IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve h hC

/-- A multicurve is compact. -/
theorem isCompact_of_isMulticurve {C : Set X} (h : IsMulticurve C) : IsCompact C :=
  Surface.IsMulticurve.isCompact h

/-- The union of two disjoint multicurves is a multicurve. -/
theorem isMulticurve_union {C D : Set X} (hC : IsMulticurve C) (hD : IsMulticurve D)
    (hCD : Disjoint C D) : IsMulticurve (C ∪ D) :=
  Surface.IsMulticurve.union hC hD hCD

/-- In a Hausdorff space a connected multicurve is a single simple closed curve which does not
bound a disc. -/
theorem isSimpleClosedCurve_of_isMulticurve_of_isConnected [T2Space X] {C : Set X}
    (h : IsMulticurve C) (hconn : IsConnected C) :
    IsSimpleClosedCurve C ∧ ¬ BoundsDisk C :=
  Surface.IsMulticurve.isSimpleClosedCurve_of_isConnected h hconn

/-- In a Hausdorff space a curve that bounds a disc is not a multicurve. -/
theorem not_isMulticurve_of_boundsDisk [T2Space X] {C : Set X}
    (h : BoundsDisk C) : ¬ IsMulticurve C :=
  Surface.BoundsDisk.not_isMulticurve h

/-- The unit circle is not a multicurve in the plane: it bounds the unit disc. -/
theorem not_isMulticurve_unit_circle : ¬ IsMulticurve (Metric.sphere (0 : ℂ) 1) :=
  Surface.not_isMulticurve_unit_circle

/-- The unit circle is a multicurve in the punctured plane. -/
theorem isMulticurve_punctured_plane_unit_circle :
    IsMulticurve {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} :=
  Surface.isMulticurve_punctured_plane_unit_circle

/-- The meridian of the torus is a multicurve. -/
theorem isMulticurve_torus_meridian : IsMulticurve {p : Circle × Circle | p.2 = 1} :=
  Surface.isMulticurve_torus_meridian

/-- The longitude of the torus is a multicurve. -/
theorem isMulticurve_torus_longitude : IsMulticurve {p : Circle × Circle | p.1 = 1} :=
  Surface.isMulticurve_torus_longitude

/-- Two parallel meridians of the torus form a multicurve with two isotopic components. -/
theorem isMulticurve_torus_two_meridians :
    IsMulticurve {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} :=
  Surface.isMulticurve_torus_two_meridians

/-- A small coordinate circle on the torus is not a multicurve. -/
theorem not_isMulticurve_torus_small_circle :
    ¬ IsMulticurve
      ((fun z : ℂ => (Circle.exp z.re, Circle.exp z.im)) '' Metric.sphere (0 : ℂ) 1) :=
  Surface.not_isMulticurve_torus_small_circle

/-- The union of the meridian and the longitude of the torus, which cross in one point, is not
a multicurve. -/
theorem not_isMulticurve_torus_figure_eight :
    ¬ IsMulticurve {p : Circle × Circle | p.1 = 1 ∨ p.2 = 1} :=
  Surface.not_isMulticurve_torus_figure_eight

/-- A homeomorphism maps multicurves to multicurves. -/
theorem isMulticurve_image_homeomorph (e : X ≃ₜ Y) {C : Set X} (h : IsMulticurve C) :
    IsMulticurve (e '' C) :=
  Surface.IsMulticurve.image_homeomorph e h

/-! ## Multicurves as diagrams

The form of the same notion for link diagrams is `Skein.SurfaceDiagram.IsMulticurve`. -/

section Diagrams

open scoped Manifold ContDiff

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A multicurve diagram whose components are simple closed curves has a multicurve as its
underlying subset. -/
theorem isMulticurve_carrier_of_isMulticurve {B : Set F} {D : Skein.SurfaceDiagram B}
    (hD : D.IsMulticurve)
    (hc : ∀ p ∈ D.carrier, IsSimpleClosedCurve (connectedComponentIn D.carrier p)) :
    IsMulticurve D.carrier :=
  hD.isMulticurve_carrier hc

variable [T2Space F]

/-- On an oriented surface, a diagram without crossings with smooth simple closed curves as
components is a multicurve diagram exactly when its underlying subset is a multicurve. -/
theorem isMulticurve_diagram_iff_isMulticurve_carrier (o : Manifold.Orientation (𝓡∂ 2) F)
    {B : Set F} {D : Skein.SurfaceDiagram B} (h0 : D.crossings = ∅)
    (hs : ∀ p ∈ D.carrier, IsSmoothSimpleClosedCurve (connectedComponentIn D.carrier p)) :
    D.IsMulticurve ↔ IsMulticurve D.carrier :=
  Skein.SurfaceDiagram.isMulticurve_iff_isMulticurve_carrier o h0 hs

/-- Every smooth multicurve of an oriented surface is both a multicurve and the underlying
subset of a multicurve diagram. -/
theorem exists_isMulticurve_diagram (o : Manifold.Orientation (𝓡∂ 2) F) {C : Set F}
    (hC : IsSmoothMulticurve C) :
    ∃ D : Skein.SurfaceDiagram (∅ : Set F), D.carrier = C ∧ D.IsMulticurve ∧ IsMulticurve C :=
  Skein.SurfaceDiagram.exists_isMulticurve_carrier_eq o hC

end Diagrams

/-! ## Isotopy

### Isotopy is an equivalence relation -/

/-- Every subset is isotopic to itself. -/
theorem isotopic_refl (C : Set X) : IsotopicB C C :=
  Surface.IsotopicB.refl C

/-- Isotopy is symmetric. -/
theorem isotopic_symm {C D : Set X} (h : IsotopicB C D) : IsotopicB D C :=
  Surface.IsotopicB.symm h

/-- Isotopy is transitive. -/
theorem isotopic_trans {C D E : Set X} (h : IsotopicB C D) (h' : IsotopicB D E) : IsotopicB C E :=
  Surface.IsotopicB.trans h h'

/-! ### Relation to other notions -/

/-- Isotopy is the same as a homotopy through embeddings, in the sense of Mathlib, from the
inclusion of the first subset to a map onto the second. -/
theorem isotopic_iff_homotopicWith {C D : Set X} :
    IsotopicB C D ↔ ∃ j : C(C, X), range j = D ∧
      ContinuousMap.HomotopicWith ((ContinuousMap.id X).restrict C) j fun f => IsEmbedding f :=
  Surface.isotopic_iff_homotopicWith

/-- Ambient isotopic subsets are isotopic. -/
theorem isotopic_of_ambientIsotopic {C D : Set X} (h : Knot.AmbientIsotopic C D) :
    IsotopicB C D :=
  Surface.IsotopicB.of_ambientIsotopic h

/-- Isotopic subsets are homeomorphic. -/
theorem nonempty_homeomorph_of_isotopic {C D : Set X} (h : IsotopicB C D) : Nonempty (C ≃ₜ D) :=
  Surface.IsotopicB.nonempty_homeomorph h

/-- A map into a subset is homotopic, in the ambient space, to a map into any isotopic subset. -/
theorem exists_homotopic_of_isotopic {Z : Type*} [TopologicalSpace Z] {C D : Set X}
    (h : IsotopicB C D) (γ : C(Z, X)) (hγ : ∀ z, γ z ∈ C) :
    ∃ δ : C(Z, X), (∀ z, δ z ∈ D) ∧ γ.Homotopic δ :=
  Surface.IsotopicB.exists_homotopic h γ hγ

/-- A subset isotopic to a simple closed curve is a simple closed curve. -/
theorem isSimpleClosedCurve_of_isotopic {C D : Set X} (h : IsotopicB C D)
    (hC : IsSimpleClosedCurve C) : IsSimpleClosedCurve D :=
  Surface.IsotopicB.isSimpleClosedCurve h hC

/-- A subset isotopic to a connected subset is connected. -/
theorem isConnected_of_isotopic {C D : Set X} (h : IsotopicB C D) (hC : IsConnected C) :
    IsConnected D :=
  Surface.IsotopicB.isConnected h hC

/-- A subset isotopic to a compact subset is compact. -/
theorem isCompact_of_isotopic {C D : Set X} (h : IsotopicB C D) (hC : IsCompact C) :
    IsCompact D :=
  Surface.IsotopicB.isCompact h hC

/-- The only subset isotopic to the empty set is the empty set. -/
theorem isotopic_empty_left_iff {D : Set X} : IsotopicB ∅ D ↔ D = ∅ :=
  Surface.IsotopicB.empty_left_iff

/-- The only subset to which the empty set is isotopic is the empty set. -/
theorem isotopic_empty_right_iff {C : Set X} : IsotopicB C ∅ ↔ C = ∅ :=
  Surface.IsotopicB.empty_right_iff

/-- A homeomorphism of the ambient spaces carries isotopic subsets to isotopic subsets. -/
theorem isotopic_image_homeomorph {C D : Set X} (h : IsotopicB C D) (e : X ≃ₜ Y) :
    IsotopicB (e '' C) (e '' D) :=
  Surface.IsotopicB.image h e

/-! ### Examples -/

/-- Two parallel meridians of the torus are isotopic. -/
theorem isotopic_torus_meridian_neg :
    IsotopicB {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = -1} :=
  Surface.isotopic_torus_meridian_neg

/-- Concentric circles of the plane are isotopic. -/
theorem isotopic_sphere_one_two :
    IsotopicB (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 2) :=
  Surface.isotopic_sphere_one_two

/-- The unit circle of the plane is isotopic to the circle of radius `2` about `3`: each point moves
on the straight line from `z` to `3 + 2 z`. -/
theorem isotopic_unit_circle_sphere_three_two :
    IsotopicB (Metric.sphere (0 : ℂ) 1) (Metric.sphere (3 : ℂ) 2) :=
  Surface.isotopicB_sphere 0 3 one_pos two_pos

/-- In the annulus `Circle × [0, ∞)` the boundary circle is isotopic to a circle in the
interior. -/
theorem isotopic_annulus_boundary_level :
    IsotopicB {p : Circle × NNReal | p.2 = 0} {p : Circle × NNReal | p.2 = 1} :=
  Surface.isotopic_annulus_boundary_level

/-- In the annulus `Circle × [0, ∞)` the boundary circle is not ambient isotopic to a circle in
the interior: isotopy is weaker than ambient isotopy. -/
theorem not_ambientIsotopic_annulus_boundary_level :
    ¬ Knot.AmbientIsotopic {p : Circle × NNReal | p.2 = 0} {p : Circle × NNReal | p.2 = 1} :=
  Surface.not_ambientIsotopic_annulus_boundary_level

/-! ### Non-examples -/

/-- The meridian and the longitude of the torus are not isotopic. -/
theorem not_isotopic_torus_meridian_longitude :
    ¬ IsotopicB {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.1 = 1} :=
  Surface.not_isotopic_torus_meridian_longitude

/-- A meridian of the torus is not isotopic to the union of two parallel meridians. -/
theorem not_isotopic_torus_meridian_two_meridians :
    ¬ IsotopicB {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} :=
  Surface.not_isotopic_torus_meridian_two_meridians

/-- A circle is not isotopic to a point. -/
theorem not_isotopic_unit_circle_singleton :
    ¬ IsotopicB (Metric.sphere (0 : ℂ) 1) {0} :=
  Surface.not_isotopic_unit_circle_singleton

/-! ## Isotopy classes of multicurves

### Classes and representatives -/

/-- Two multicurves have the same class exactly when they are isotopic. -/
theorem mk_eq_mk_iff {C D : Set X} (hC : IsMulticurve C) (hD : IsMulticurve D) :
    MulticurveClass.mk C hC = MulticurveClass.mk D hD ↔ IsotopicB C D :=
  Surface.MulticurveClass.mk_eq_mk_iff hC hD

/-- Every class is the class of a multicurve. -/
theorem exists_mk_eq (c : MulticurveClass X) :
    ∃ (C : Set X) (hC : IsMulticurve C), MulticurveClass.mk C hC = c :=
  Surface.MulticurveClass.exists_mk_eq c

/-- A subset is a member of the class of a multicurve `D` exactly when it is a multicurve
isotopic to `D`. -/
theorem mem_mk_iff {C D : Set X} (hD : IsMulticurve D) :
    C ∈ MulticurveClass.mk D hD ↔ IsMulticurve C ∧ IsotopicB C D :=
  ⟨fun ⟨h, e⟩ => ⟨h, (mk_eq_mk_iff h hD).1 e⟩, fun ⟨h, e⟩ => ⟨h, (mk_eq_mk_iff h hD).2 e⟩⟩

/-- Every class has a member, and the members of a class are multicurves. -/
theorem exists_mem (c : MulticurveClass X) : ∃ C : Set X, C ∈ c ∧ IsMulticurve C := by
  obtain ⟨C, hC, rfl⟩ := exists_mk_eq c
  exact ⟨C, ⟨hC, rfl⟩, hC⟩

/-- Ambient isotopic multicurves have the same class. -/
theorem mk_eq_mk_of_ambientIsotopic {C D : Set X} (hC : IsMulticurve C) (hD : IsMulticurve D)
    (h : Knot.AmbientIsotopic C D) : MulticurveClass.mk C hC = MulticurveClass.mk D hD :=
  (mk_eq_mk_iff hC hD).2 (IsotopicB.of_ambientIsotopic h)

/-- The class of the empty multicurve contains the empty multicurve alone. -/
theorem mk_empty_eq_mk_iff {C : Set X} (h : IsMulticurve (∅ : Set X)) (hC : IsMulticurve C) :
    MulticurveClass.mk ∅ h = MulticurveClass.mk C hC ↔ C = ∅ :=
  Surface.MulticurveClass.mk_empty_eq_mk_iff h hC

/-- Multicurves with the same class are homeomorphic. -/
theorem nonempty_homeomorph_of_mk_eq_mk {C D : Set X} (hC : IsMulticurve C) (hD : IsMulticurve D)
    (h : MulticurveClass.mk C hC = MulticurveClass.mk D hD) : Nonempty (C ≃ₜ D) :=
  ((mk_eq_mk_iff hC hD).1 h).nonempty_homeomorph

/-! ### The torus -/

/-- Two parallel meridians of the torus have the same class. -/
theorem mk_torus_meridian_eq_mk_neg (h₁ : IsMulticurve {p : Circle × Circle | p.2 = 1})
    (h₂ : IsMulticurve {p : Circle × Circle | p.2 = -1}) :
    MulticurveClass.mk _ h₁ = MulticurveClass.mk _ h₂ :=
  (mk_eq_mk_iff _ _).2 Surface.isotopic_torus_meridian_neg

/-- The meridian and the longitude of the torus have different classes. -/
theorem mk_torus_meridian_ne_mk_longitude (h₁ : IsMulticurve {p : Circle × Circle | p.2 = 1})
    (h₂ : IsMulticurve {p : Circle × Circle | p.1 = 1}) :
    MulticurveClass.mk _ h₁ ≠ MulticurveClass.mk _ h₂ :=
  fun h => Surface.not_isotopic_torus_meridian_longitude ((mk_eq_mk_iff _ _).1 h)

/-- One meridian and two parallel meridians of the torus have different classes. -/
theorem mk_torus_meridian_ne_mk_two_meridians
    (h₁ : IsMulticurve {p : Circle × Circle | p.2 = 1})
    (h₂ : IsMulticurve {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}) :
    MulticurveClass.mk _ h₁ ≠ MulticurveClass.mk _ h₂ :=
  fun h => Surface.not_isotopic_torus_meridian_two_meridians ((mk_eq_mk_iff _ _).1 h)

/-- The class of the meridian of the torus is not the class of the empty multicurve. -/
theorem mk_empty_ne_mk_torus_meridian (h : IsMulticurve (∅ : Set (Circle × Circle)))
    (h₁ : IsMulticurve {p : Circle × Circle | p.2 = 1}) :
    MulticurveClass.mk _ h ≠ MulticurveClass.mk _ h₁ := by
  intro he
  have h1 : ((1 : Circle), (1 : Circle)) ∈ {p : Circle × Circle | p.2 = 1} := rfl
  rw [(mk_empty_eq_mk_iff h h₁).1 he] at h1
  exact h1

/-! ### A surface with boundary -/

/-- The level circles of the annulus `Circle × [0, ∞)` are multicurves. -/
theorem isMulticurve_annulus_level (y : NNReal) : IsMulticurve {p : Circle × NNReal | p.2 = y} :=
  Surface.isMulticurve_circle_prod_level y

/-- In the annulus `Circle × [0, ∞)` the boundary circle and a parallel circle in the interior
have the same class, although no homeomorphism of the annulus carries one to the other. -/
theorem mk_annulus_boundary_eq_mk_level (h₀ : IsMulticurve {p : Circle × NNReal | p.2 = 0})
    (h₁ : IsMulticurve {p : Circle × NNReal | p.2 = 1}) :
    MulticurveClass.mk _ h₀ = MulticurveClass.mk _ h₁ :=
  (mk_eq_mk_iff _ _).2 Surface.isotopic_annulus_boundary_level

/-! ### A space without simple closed curves -/

/-- The real line contains no simple closed curve, so its only multicurve is the empty one and
there is exactly one class. -/
theorem eq_mk_empty_real (h : IsMulticurve (∅ : Set ℝ)) (c : MulticurveClass ℝ) :
    c = MulticurveClass.mk ∅ h := by
  obtain ⟨C, hC, rfl⟩ := exists_mk_eq c
  have hC' : C = ∅ := by
    obtain ⟨n, c, hc, -, rfl⟩ := hC
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (Surface.not_isSimpleClosedCurve_real _ (hc ⟨0, hn⟩).1).elim
  subst hC'
  rfl

/-! ### The plane and the torus, by the Schoenflies theorem -/

/-- In the plane every simple closed curve bounds a disc, so the only multicurve of the plane is
the empty one. -/
theorem isMulticurve_complex_iff {C : Set ℂ} : IsMulticurve C ↔ C = ∅ :=
  Surface.isMulticurve_complex_iff

/-- The plane has exactly one isotopy class of multicurves, that of the empty multicurve. -/
theorem eq_mk_empty_complex (h : IsMulticurve (∅ : Set ℂ)) (c : MulticurveClass ℂ) :
    c = MulticurveClass.mk ∅ h := by
  obtain ⟨C, hC, rfl⟩ := exists_mk_eq c
  have hC' : C = ∅ := Surface.isMulticurve_complex_iff.1 hC
  subst hC'
  rfl

/-- On the torus a simple closed curve is a multicurve exactly when it is not contractible:
there the curves bounding a disc are the null-homotopic ones. -/
theorem isMulticurve_torus_iff_not_isContractibleCurve {C : Set (Circle × Circle)}
    (h : IsSimpleClosedCurve C) : IsMulticurve C ↔ ¬ IsContractibleCurve C :=
  ⟨fun hm hc => (IsContractibleCurve.boundsDisk_torus hc).not_isMulticurve hm,
    h.isMulticurve_of_not_isContractibleCurve⟩

/-- Two disjoint simple closed curves of the torus, neither of which bounds a disc, are
isotopic. -/
theorem isotopic_torus_of_disjoint {C D : Set (Circle × Circle)} (hC : IsSimpleClosedCurve C)
    (hC' : ¬ BoundsDisk C) (hD : IsSimpleClosedCurve D) (hD' : ¬ BoundsDisk D)
    (hdisj : Disjoint C D) : IsotopicB C D :=
  IsotopicB.of_ambientIsotopic (Surface.ambientIsotopic_torus_of_disjoint hC hC' hD hD' hdisj)

/-- Two disjoint simple closed curves of the torus that are multicurves have the same class: on
the torus disjoint curves that do not bound discs are parallel. -/
theorem mk_eq_mk_torus_of_disjoint {C D : Set (Circle × Circle)} (hC : IsMulticurve C)
    (hD : IsMulticurve D) (hC' : IsSimpleClosedCurve C) (hD' : IsSimpleClosedCurve D)
    (hdisj : Disjoint C D) : MulticurveClass.mk C hC = MulticurveClass.mk D hD :=
  (mk_eq_mk_iff hC hD).2 (IsotopicB.of_ambientIsotopic
    (Surface.ambientIsotopic_torus_of_disjoint hC' (fun h => h.not_isMulticurve hC) hD'
      (fun h => h.not_isMulticurve hD) hdisj))

/-! ### The punctured plane: the multicurves of an annulus, classified -/

/-- A multicurve of a Hausdorff space has finitely many connected components. -/
theorem finite_connectedComponents_of_isMulticurve [T2Space X] {C : Set X}
    (h : IsMulticurve C) : Finite (ConnectedComponents ↥C) :=
  h.finite_connectedComponents

/-- The concentric circles of radii `1`, `2`, …, `2 ^ (n - 1)` about the puncture form a
multicurve of the punctured plane. -/
theorem isMulticurve_punctured_plane_concentric (n : ℕ) :
    IsMulticurve {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = 2 ^ k} :=
  Surface.isMulticurve_concentric n

/-- Every multicurve of the punctured plane is isotopic to concentric circles about the
puncture, as many as it has connected components. -/
theorem isotopic_punctured_plane_concentric {C : Set {z : ℂ // z ≠ 0}} (h : IsMulticurve C) :
    IsotopicB C
      {x : {z : ℂ // z ≠ 0} | ∃ k < Nat.card (ConnectedComponents ↥C), ‖(x : ℂ)‖ = 2 ^ k} :=
  IsotopicB.of_ambientIsotopic h.ambientIsotopic_concentric

/-- Two multicurves of the punctured plane are isotopic exactly when they have the same number
of connected components. -/
theorem isotopic_punctured_plane_iff {C D : Set {z : ℂ // z ≠ 0}} (hC : IsMulticurve C)
    (hD : IsMulticurve D) :
    IsotopicB C D ↔ Nat.card (ConnectedComponents ↥C) = Nat.card (ConnectedComponents ↥D) :=
  Surface.isotopic_punctured_plane_iff hC hD

/-- For multicurves of the punctured plane, a surface without boundary, isotopy through
embeddings is the same as ambient isotopy. -/
theorem isotopic_punctured_plane_iff_ambientIsotopic {C D : Set {z : ℂ // z ≠ 0}}
    (hC : IsMulticurve C) (hD : IsMulticurve D) : IsotopicB C D ↔ Knot.AmbientIsotopic C D :=
  Surface.isotopic_punctured_plane_iff_ambientIsotopic hC hD

/-- The isotopy classes of multicurves of the punctured plane correspond to the natural numbers:
the classes of the `n` concentric circles, `n = 0, 1, 2, …`, are pairwise different and there is
no other class. -/
theorem bijective_mk_punctured_plane_concentric :
    Function.Bijective fun n : ℕ =>
      MulticurveClass.mk {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = 2 ^ k}
        (isMulticurve_punctured_plane_concentric n) :=
  Surface.bijective_mk_concentric

end Surface.MulticurveSanity
