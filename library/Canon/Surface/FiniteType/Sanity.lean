/-
Tests for surfaces of finite type.
-/
import Canon.Surface.FiniteType
import Canon.Surface.Basic.Sanity
import Canon.Surface.Punctured.Sanity
import Canon.Manifold.Models.ClosedBall
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.InfiniteDiscs
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeComponents
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Surface.IsFiniteType`

A connected space is a surface of finite type exactly when it is a closed orientable surface
with finitely many points removed, and the notion is invariant under homeomorphism.  The plane,
the sphere, the torus, the twice punctured sphere and any closed surface with a finite set of
points removed are of finite type; so is the empty surface, which has no component.

Every compact surface qualifies through its interior: the interior of a surface of genus `g`
with `n` boundary circles and `p` punctures is a closed surface of genus `g` with `n + p` points
removed.  The interiors of the closed annulus, of the closed disc and of the closed half-plane
are examples, and so is the one-holed torus without its boundary circle.  The surface of genus
`g` with `n` boundary circles and `p` punctures itself is of finite type exactly when `n = 0`.

A disjoint sum is of finite type exactly when both parts are: two disjoint planes, and two
closed surfaces of any two genera side by side, are of finite type, while the torus and the real
line side by side are not.  The closed disc and the closed half-plane themselves, which have a
boundary, are not of finite type; neither is the real line, which is connected and no surface,
nor a surface with infinitely many components, each of which is a sphere without a point, nor
the real projective plane, a closed surface that is not orientable.
-/

namespace Surface.FiniteTypeSanity

open scoped Manifold ContDiff
open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Property.  A closed orientable surface of genus `g` with `p` points removed is of finite
type. -/
theorem isFiniteType_of_isOfType {g p : ℕ} (h : IsOfType X g 0 p) : IsFiniteType X := by
  have : ConnectedSpace X := BasicSanity.connectedSpace_of_isOfType h
  refine ⟨Finite.of_subsingleton, fun x => ⟨g, p, ?_⟩⟩
  have hx : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  exact h.of_homeomorph ((Homeomorph.setCongr hx).trans (Homeomorph.Set.univ _)).symm

/-- The source's notion.  A connected space is a surface of finite type exactly when it is a
closed orientable surface of some genus with finitely many points removed. -/
theorem isFiniteType_iff_exists_isOfType [ConnectedSpace X] :
    IsFiniteType X ↔ ∃ g p : ℕ, IsOfType X g 0 p := by
  constructor
  · intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨g, p, hgp⟩ := h.2 x
    have hx : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
    exact ⟨g, p, hgp.of_homeomorph ((Homeomorph.setCongr hx).trans (Homeomorph.Set.univ _))⟩
  · rintro ⟨g, p, hgp⟩
    exact isFiniteType_of_isOfType hgp

/-- The source's wording.  A connected space is a surface of finite type exactly when some map
presents it as a closed orientable surface with finitely many points removed, in the sense of
`Surface.IsPuncturedSurface`: the closed surface is the standard one of some genus `g` and `p` of
its points lie outside the image. -/
theorem isFiniteType_iff_exists_isPuncturedSurface [ConnectedSpace X] :
    IsFiniteType X ↔ ∃ (g p : ℕ) (ι : X → standard g), IsPuncturedSurface ι g p := by
  rw [isFiniteType_iff_exists_isOfType]
  exact exists₂_congr fun g p => PuncturedSanity.isOfType_iff_exists_isPuncturedSurface

/-- Property.  A space homeomorphic to a surface of finite type is a surface of finite type. -/
theorem isFiniteType_of_homeomorph (e : X ≃ₜ Y) (h : IsFiniteType X) : IsFiniteType Y := by
  have himg : ∀ x : X, e '' connectedComponent x = connectedComponent (e x) := by
    intro x
    refine Subset.antisymm (e.continuous.image_connectedComponent_subset x) fun y hy => ?_
    have h1 := e.symm.continuous.image_connectedComponent_subset (e x) (mem_image_of_mem _ hy)
    rw [e.symm_apply_apply] at h1
    exact ⟨e.symm y, h1, e.apply_symm_apply y⟩
  obtain ⟨hfin, h3⟩ := h
  refine ⟨?_, fun y => ?_⟩
  · refine Finite.of_surjective (Continuous.connectedComponentsMap e.continuous) fun c => ?_
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨((e.symm y : X) : ConnectedComponents X), congrArg _ (e.apply_symm_apply y)⟩
  · obtain ⟨g, p, hgp⟩ := h3 (e.symm y)
    have k := (e.image (connectedComponent (e.symm y))).trans
      (Homeomorph.setCongr (himg (e.symm y)))
    rw [e.apply_symm_apply] at k
    exact ⟨g, p, hgp.of_homeomorph k⟩

/-- Example.  The plane, a sphere without a point, is of finite type. -/
theorem isFiniteType_plane : IsFiniteType (EuclideanSpace ℝ (Fin 2)) :=
  isFiniteType_of_isOfType BasicSanity.isOfType_plane

/-- Example.  The torus `Circle × Circle`, a closed surface of genus one, is of finite type. -/
theorem isFiniteType_torus : IsFiniteType (Circle × Circle) :=
  isFiniteType_of_isOfType BasicSanity.isOfType_torus

/-- Example.  The unit sphere, a closed surface of genus zero, is of finite type. -/
theorem isFiniteType_sphere : IsFiniteType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isFiniteType_of_isOfType BasicSanity.isOfType_sphere

/-- The source's wording.  What is left of a surface of genus `g` with `p` punctures after
removing a finite set of points is of finite type; for `p = 0` this is a closed surface with
finitely many points removed. -/
theorem isFiniteType_compl_finset {g p : ℕ} (h : IsOfType X g 0 p) (V : Finset X) :
    IsFiniteType {x : X // x ∉ V} :=
  isFiniteType_of_isOfType (h.compl_finset V)

open scoped Classical in
/-- Example.  The twice punctured sphere, an open annulus: what is left of the unit sphere after
removing two of its points is of finite type. -/
theorem isFiniteType_sphere_compl_pair (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsFiniteType {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 //
      x ∉ ({a, b} : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))} :=
  isFiniteType_compl_finset BasicSanity.isOfType_sphere _

/-- Example.  The interior of the closed unit disc, a compact surface with boundary, is of
finite type: it is the open disc, a sphere without a point. -/
theorem isFiniteType_interior_closedBall :
    IsFiniteType ((𝓡∂ 2).interior (Manifold.ClosedBall 2)) := by
  refine isFiniteType_of_isOfType (g := 0) (p := 1) ?_
  have hI : (𝓡∂ 2).interior (Manifold.ClosedBall 2) = {x | ‖x.val‖ < 1} :=
    Manifold.ClosedBall.interior_eq
  let e₁ : ↥{x : Manifold.ClosedBall 2 | ‖x.val‖ < 1} ≃ₜ
      ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    { toFun := fun x => ⟨x.1.val, mem_ball_zero_iff.2 x.2⟩
      invFun := fun y => ⟨Manifold.ClosedBall.mk y.1 (mem_ball_zero_iff.1 y.2).le,
        mem_ball_zero_iff.1 y.2⟩
      left_inv := fun x => Subtype.ext (Manifold.ClosedBall.ext rfl)
      right_inv := fun y => Subtype.ext rfl
      continuous_toFun :=
        (Manifold.ClosedBall.continuous_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine Manifold.ClosedBall.isEmbedding_val.continuous_iff.2 ?_
        exact continuous_subtype_val }
  exact BasicSanity.isOfType_plane.of_homeomorph
    (Homeomorph.unitBall.trans (e₁.symm.trans (Homeomorph.setCongr hI.symm)))

/-- Example.  The interior of the closed half-plane, a surface whose boundary is a line, is of
finite type: it is the open half-plane, homeomorphic to the plane, a sphere without a point. -/
theorem isFiniteType_interior_halfPlane :
    IsFiniteType ((𝓡∂ 2).interior (EuclideanHalfSpace 2)) := by
  refine isFiniteType_of_isOfType (g := 0) (p := 1) ?_
  have hI : (𝓡∂ 2).interior (EuclideanHalfSpace 2) = {x | 0 < x.1 0} := by
    ext x
    change extChartAt (𝓡∂ 2) x x ∈ interior (range (𝓡∂ 2)) ↔ _
    rw [extChartAt_self_apply, interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  let e₁ : ↥{x : EuclideanHalfSpace 2 | 0 < x.1 0} ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => !₂[Real.log (x.1.1 0), x.1.1 1]
      invFun := fun y => ⟨⟨!₂[Real.exp (y 0), y 1], by simpa using (Real.exp_pos (y 0)).le⟩,
        by simpa using Real.exp_pos (y 0)⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        ext i
        fin_cases i
        · simpa using Real.exp_log x.2
        · simp
      right_inv := fun y => by
        ext i
        fin_cases i <;> simp
      continuous_toFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        have h0 : Continuous fun x : ↥{x : EuclideanHalfSpace 2 | 0 < x.1 0} => x.1.1 0 :=
          (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
            (continuous_subtype_val.comp continuous_subtype_val))
        have h1 : Continuous fun x : ↥{x : EuclideanHalfSpace 2 | 0 < x.1 0} => x.1.1 1 :=
          (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp
            (continuous_subtype_val.comp continuous_subtype_val))
        fin_cases i
        · exact h0.log fun x => x.2.ne'
        · exact h1
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 0 :=
          (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
        have h1 : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 1 :=
          (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
        fin_cases i
        · exact Real.continuous_exp.comp h0
        · exact h1 }
  exact BasicSanity.isOfType_plane.of_homeomorph (e₁.symm.trans (Homeomorph.setCongr hI.symm))

/-- The source's wording.  Every compact surface qualifies: let `F` be a surface with boundary,
a manifold modelled on a space of dimension two, of genus `g` with `n` boundary circles and `p`
punctures; for `p = 0` it is compact.  Its interior is a closed surface of genus `g` with `n + p`
points removed, so the interior of `F` is of finite type. -/
theorem isFiniteType_interior_of_isOfType {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {F : Type*}
    [TopologicalSpace F] [ChartedSpace H F] (hE : Module.finrank ℝ E = 2) {g n p : ℕ}
    (h : IsOfType F g n p) : IsFiniteType (I.interior F) :=
  isFiniteType_of_isOfType (h.interior I hE)

/-- Example.  The interior of the closed annulus `Circle × [0, 1]`, a compact surface with two
boundary circles, is of finite type: it is a sphere without two points. -/
theorem isFiniteType_interior_cylinder :
    IsFiniteType (((𝓡 1).prod (𝓡∂ 1)).interior (Circle × unitInterval)) :=
  isFiniteType_interior_of_isOfType _ (by simp [Module.finrank_prod]) isOfType_cylinder

/-- Property.  A surface of genus `g` with `n` boundary circles and `p` punctures is of finite
type exactly when it has no boundary circle. -/
theorem isFiniteType_iff_of_isOfType {g n p : ℕ} (h : IsOfType X g n p) :
    IsFiniteType X ↔ n = 0 := by
  have : ConnectedSpace X := BasicSanity.connectedSpace_of_isOfType h
  rw [isFiniteType_iff_exists_isOfType]
  constructor
  · rintro ⟨g', p', h'⟩
    exact (BasicSanity.type_unique h h').2.1
  · rintro rfl
    exact ⟨g, p, h⟩

/-- Non-example.  The one-holed torus, the torus `Circle × Circle` minus the open disc
`Re z + Re w + 3 Re z Re w > 1`, is not of finite type: it is a compact surface of genus one
with one boundary circle. -/
theorem not_isFiniteType_oneHoledTorus :
    ¬ IsFiniteType ↥{q : Circle × Circle |
      (q.1 : ℂ).re + (q.2 : ℂ).re + 3 * (q.1 : ℂ).re * (q.2 : ℂ).re ≤ 1} := fun h =>
  one_ne_zero ((isFiniteType_iff_of_isOfType isOfType_oneHoledTorus).1 h)

/-- Example.  The one-holed torus without its boundary circle is of finite type: its points with
a neighbourhood homeomorphic to an open subset of the plane form a torus with one point
removed. -/
theorem isFiniteType_planarPoints_oneHoledTorus :
    IsFiniteType {x : ↥{q : Circle × Circle |
        (q.1 : ℂ).re + (q.2 : ℂ).re + 3 * (q.1 : ℂ).re * (q.2 : ℂ).re ≤ 1} //
          IsPlanarAt x} ∧
      IsOfType {x : ↥{q : Circle × Circle |
        (q.1 : ℂ).re + (q.2 : ℂ).re + 3 * (q.1 : ℂ).re * (q.2 : ℂ).re ≤ 1} //
          IsPlanarAt x} 1 0 1 :=
  ⟨isFiniteType_of_isOfType isOfType_oneHoledTorus.setOf_isPlanarAt,
    isOfType_oneHoledTorus.setOf_isPlanarAt⟩

/-- Non-example.  The closed unit disc itself is not of finite type: it is connected and has a
boundary circle, and a closed surface with finitely many points removed has none. -/
theorem not_isFiniteType_closedBall :
    ¬ IsFiniteType (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have : ConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    BasicSanity.connectedSpace_of_isOfType BasicSanity.isOfType_closedDisc
  intro h
  obtain ⟨g, p, hgp⟩ := isFiniteType_iff_exists_isOfType.1 h
  exact absurd (hgp.boundaryCount_eq BasicSanity.isOfType_closedDisc) (by norm_num)

/-- Non-example.  The closed half-plane itself is not of finite type: it is connected, and no
neighbourhood of a point of its edge is homeomorphic to an open subset of the plane. -/
theorem not_isFiniteType_halfPlane : ¬ IsFiniteType (EuclideanHalfSpace 2) := by
  intro h
  obtain ⟨g, p, hgp⟩ := isFiniteType_iff_exists_isOfType.1 h
  have hplanar : ∀ s : EuclideanHalfSpace 2, IsPlanarAt s := hgp.forall_isPlanarAt_iff.2 rfl
  have hb : (𝓡∂ 2).IsBoundaryPoint (0 : EuclideanHalfSpace 2) := by
    rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    rfl
  exact not_isPlanarAt_of_isBoundaryPoint (𝓡∂ 2) finrank_euclideanSpace_fin hb (hplanar 0)

/-- Non-example.  The real projective plane, a closed surface that is not orientable, is not of
finite type: if `q` is a quotient map from the unit sphere of `ℝ³` onto a space `Y` whose fibres
are the pairs of antipodal points, then `Y` is not a surface of finite type. -/
theorem not_isFiniteType_projectivePlane {Y : Type*} [TopologicalSpace Y]
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hq : Topology.IsQuotientMap q)
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x) : ¬ IsFiniteType Y := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    BasicSanity.connectedSpace_of_isOfType BasicSanity.isOfType_sphere
  have : ConnectedSpace Y := hq.surjective.connectedSpace hq.continuous
  rw [isFiniteType_iff_exists_isOfType]
  rintro ⟨g, p, h⟩
  exact BasicSanity.not_isOfType_projectivePlane hq hfib g 0 p h

/-- Non-example.  A concrete real projective plane: the quotient of the unit sphere of `ℝ³` by
the action of the two unit scalars `1` and `-1` is not of finite type. -/
theorem not_isFiniteType_sphere_mod_antipodal :
    ¬ IsFiniteType (MulAction.orbitRel.Quotient (Metric.sphere (0 : ℝ) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    BasicSanity.connectedSpace_of_isOfType BasicSanity.isOfType_sphere
  have : ConnectedSpace (MulAction.orbitRel.Quotient (Metric.sphere (0 : ℝ) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk'
  rw [isFiniteType_iff_exists_isOfType]
  rintro ⟨g, p, h⟩
  exact BasicSanity.not_isOfType_sphere_mod_antipodal g 0 p h

/-- Example.  The empty surface is of finite type: it is a closed surface with no component. -/
theorem isFiniteType_of_isEmpty [IsEmpty X] : IsFiniteType X :=
  ⟨Finite.of_surjective _ ConnectedComponents.surjective_coe, fun x => isEmptyElim x⟩

/-- Property.  A disjoint sum of two spaces is a surface of finite type exactly when both are:
its components are the components of the two parts, each with its own type. -/
theorem isFiniteType_sum_iff : IsFiniteType (X ⊕ Y) ↔ IsFiniteType X ∧ IsFiniteType Y := by
  constructor
  · rintro ⟨hfin, h⟩
    obtain ⟨hX, hY⟩ := finite_connectedComponents_sum_iff.1 hfin
    refine ⟨⟨hX, fun a => ?_⟩, hY, fun b => ?_⟩
    · obtain ⟨g, p, hgp⟩ := h (Sum.inl a)
      exact ⟨g, p, (isOfType_connectedComponent_sumInl_iff a).1 hgp⟩
    · obtain ⟨g, p, hgp⟩ := h (Sum.inr b)
      exact ⟨g, p, (isOfType_connectedComponent_sumInr_iff b).1 hgp⟩
  · rintro ⟨⟨hX, h₁⟩, hY, h₂⟩
    refine ⟨finite_connectedComponents_sum_iff.2 ⟨hX, hY⟩, ?_⟩
    rintro (a | b)
    · obtain ⟨g, p, hgp⟩ := h₁ a
      exact ⟨g, p, (isOfType_connectedComponent_sumInl_iff a).2 hgp⟩
    · obtain ⟨g, p, hgp⟩ := h₂ b
      exact ⟨g, p, (isOfType_connectedComponent_sumInr_iff b).2 hgp⟩

/-- Example.  Two disjoint planes form a surface of finite type with two components. -/
theorem isFiniteType_sum_plane :
    IsFiniteType (EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) :=
  isFiniteType_sum_iff.2 ⟨isFiniteType_plane, isFiniteType_plane⟩

/-- Example.  Two closed surfaces of genera `g` and `g'` side by side form a surface of finite
type; its two components have different types when `g ≠ g'`, as for the sphere and the torus. -/
theorem isFiniteType_sum_standard (g g' : ℕ) : IsFiniteType (standard g ⊕ standard g') :=
  isFiniteType_sum_iff.2
    ⟨isFiniteType_of_isOfType (isOfType_of_homeomorph_standard (Homeomorph.refl _)),
      isFiniteType_of_isOfType (isOfType_of_homeomorph_standard (Homeomorph.refl _))⟩

/-- Non-example.  A surface made of infinitely many disjoint open discs, those about the points
`(3 n, 0)` of the plane, is not of finite type, although each of its components is a sphere
without a point. -/
theorem not_isFiniteType_discs :
    (∀ x : infiniteDiscs, IsOfType (connectedComponent x) 0 0 1) ∧
      ¬ IsFiniteType infiniteDiscs :=
  ⟨fun x => (nonempty_homeomorph_connectedComponent_infiniteDiscs x).elim fun e =>
      BasicSanity.isOfType_plane.of_homeomorph e.symm,
    fun h => not_finite_connectedComponents_infiniteDiscs h.1⟩

/-- Non-example.  The real line, a connected manifold of dimension one, is not a surface of
finite type: a small punctured disc about a point of a surface is connected, and what is left of
an interval after removing a point is not. -/
theorem not_isFiniteType_real : ¬ IsFiniteType ℝ := by
  intro h
  obtain ⟨g, p, hgp⟩ := isFiniteType_iff_exists_isOfType.1 h
  obtain ⟨e, he⟩ := (BasicSanity.forall_locally_planar_iff hgp).2 rfl (0 : ℝ)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e 0) (e.map_source he)
  have hconn := (isConnected_ball_diff_center (e 0) hr).isPreconnected.image e.symm
    (e.continuousOn_symm.mono (sdiff_subset.trans hball))
  have hopen : IsOpen (e.symm '' Metric.ball (e 0) r) :=
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by simpa using hball)
  have h0 : (0 : ℝ) ∈ e.symm '' Metric.ball (e 0) r :=
    ⟨e 0, Metric.mem_ball_self hr, e.left_inv he⟩
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hmem : ∀ t : ℝ, |t| < δ → t ≠ 0 →
      t ∈ e.symm '' (Metric.ball (e 0) r \ {e 0}) := by
    intro t ht ht0
    obtain ⟨y, hy, rfl⟩ := hδball (by simpa [Real.dist_eq] using ht)
    refine ⟨y, ⟨hy, fun hy0 => ht0 ?_⟩, rfl⟩
    rw [mem_singleton_iff.1 hy0, e.left_inv he]
  have hsub := hconn.Icc_subset (hmem (-(δ / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
    (by linarith)) (hmem (δ / 2) (by rw [abs_of_pos] <;> linarith) (by linarith))
  obtain ⟨y, ⟨hy, hy0⟩, hy1⟩ :=
    hsub (show (0 : ℝ) ∈ Icc (-(δ / 2)) (δ / 2) from ⟨by linarith, by linarith⟩)
  refine hy0 ?_
  have := congrArg e hy1
  rw [e.right_inv (hball hy)] at this
  exact this

/-- Non-example.  The torus and the real line side by side are not a surface of finite type:
there are two components, and one component that is no surface is enough. -/
theorem not_isFiniteType_sum_torus_real : ¬ IsFiniteType (Circle × Circle ⊕ ℝ) := fun h =>
  not_isFiniteType_real (isFiniteType_sum_iff.1 h).2

end Surface.FiniteTypeSanity
