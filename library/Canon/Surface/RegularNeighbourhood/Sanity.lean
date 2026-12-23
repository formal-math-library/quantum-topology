/-
Tests of regular neighbourhoods in surfaces.
-/
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.RegularNeighbourhood
import Canon.Surface.RegularNeighbourhood

/-!
# Tests for `Surface.IsRegularNeighbourhood`

Examples: a closed disc around its centre, a round annulus around the unit circle, a band of the
torus around a meridian and the torus around itself.  Non-examples: the whole torus around a
meridian, a disc around a circle or around a point of its boundary, the whole plane around a point,
two tangent discs, a segment of the line, the closed disc around its centre in itself, where it has
no frontier, and a disc that touches the boundary of the half-plane.
Properties: invariance under homeomorphisms, the neighbourhood is closed, it contains what it
surrounds away from its frontier, and its frontier is its boundary as a surface.
-/

namespace Surface.RegularNeighbourhoodSanity

open Set Metric Function NeighbourhoodExamples
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The closed unit disc is a regular neighbourhood of its centre. -/
theorem isRegularNeighbourhood_disc :
    IsRegularNeighbourhood (closedBall (0 : ℂ) 1) {0} := by
  refine ⟨isCompact_closedBall _ _, ?_, ?_, ⟨1, fun _ => sphere 0 1,
    fun _ => isSimpleClosedCurve_unit_circle, fun i j h => absurd (Subsingleton.elim i j) h, ?_⟩,
    isDeformationRetract_point (convex_closedBall _ _) (mem_closedBall_self zero_le_one),
    fun x _ => isPlanarAt_complex x⟩
  · rw [interior_closedBall _ one_ne_zero]
    simp
  · rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
  · rw [frontier_closedBall _ one_ne_zero, iUnion_const]

/-- The round annulus `1/2 ≤ ‖z‖ ≤ 2` is a regular neighbourhood of the unit circle. -/
theorem isRegularNeighbourhood_annulus :
    IsRegularNeighbourhood annulus (sphere (0 : ℂ) 1) := by
  refine ⟨isCompact_annulus, ?_, closure_interior_annulus,
    ⟨2, ![sphere 0 (1 / 2), sphere 0 2], ?_, ?_, ?_⟩, isDeformationRetract_annulus, fun x _ => isPlanarAt_complex x⟩
  · intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [interior_annulus]
    exact ⟨by rw [hz]; norm_num, by rw [hz]; norm_num⟩
  · intro i
    fin_cases i
    exacts [isSimpleClosedCurve_sphere 0 (by norm_num), isSimpleClosedCurve_sphere 0 two_pos]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [Function.onFun, Set.disjoint_left] at hij ⊢ <;> intro z hz <;> norm_num [hz]
  · rw [frontier_annulus]
    ext z
    simp [Fin.exists_fin_two]

/-- On the torus the band `Re w ≥ 0` is a regular neighbourhood of the meridian `w = 1`. -/
theorem isRegularNeighbourhood_band :
    IsRegularNeighbourhood band {p : Circle × Circle | p.2 = 1} := by
  refine ⟨isCompact_band, ?_, closure_interior_band,
    ⟨2, ![{p | p.2 = Circle.exp (Real.pi / 2)}, {p | p.2 = Circle.exp (-(Real.pi / 2))}],
      ?_, ?_, ?_⟩, isDeformationRetract_band, fun x _ => isPlanarAt_circle_prod_circle x⟩
  · intro p (hp : p.2 = 1)
    rw [interior_band]
    simp [hp]
  · intro i
    fin_cases i <;> exact isSimpleClosedCurve_level _
  · have hne : Circle.exp (Real.pi / 2) ≠ Circle.exp (-(Real.pi / 2)) := fun h => by
      have := congrArg (fun w : Circle => (w : ℂ).im) h
      simp [Circle.coe_exp] at this
      linarith
    rw [Circle.exp_neg] at hne
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [Function.onFun, Set.disjoint_left, hne, hne.symm] at hij ⊢
  · rw [frontier_band]
    ext p
    simp [Fin.exists_fin_two]

/-- The torus is a regular neighbourhood of itself, with no boundary curves. -/
theorem isRegularNeighbourhood_torus_self :
    IsRegularNeighbourhood (univ : Set (Circle × Circle)) univ :=
  ⟨isCompact_univ, by simp, by simp,
    ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩,
    ⟨.id _, fun _ => mem_univ _, ⟨.refl _ _⟩⟩, fun x _ => isPlanarAt_circle_prod_circle x⟩

/-- The whole torus retracts onto a meridian and is no regular neighbourhood of it: it does not
deformation retract onto it. -/
theorem not_isRegularNeighbourhood_torus :
    ¬ IsRegularNeighbourhood (univ : Set (Circle × Circle)) {p : Circle × Circle | p.2 = 1} := by
  rintro ⟨-, -, -, -, ⟨r, hr, ⟨H⟩⟩, -⟩
  let ι : C(Circle, (univ : Set (Circle × Circle))) := ⟨fun w => ⟨(1, w), mem_univ _⟩, by fun_prop⟩
  let π : C((univ : Set (Circle × Circle)), Circle) := ⟨fun x => x.1.2, by fun_prop⟩
  refine Circle.not_nullhomotopic_id ⟨1, ?_⟩
  have h1 : π.comp (r.comp ι) = ContinuousMap.const Circle 1 := by
    ext w
    exact congrArg _ (hr (ι w))
  have h2 : π.comp ((ContinuousMap.id _).comp ι) = ContinuousMap.id Circle := rfl
  rw [← h1, ← h2]
  exact .comp (.refl π) (.comp ⟨H.toHomotopy⟩ (.refl ι))

/-- A closed disc is no regular neighbourhood of a circle inside it. -/
theorem not_isRegularNeighbourhood_disc_circle :
    ¬ IsRegularNeighbourhood (closedBall (0 : ℂ) 2) (sphere (0 : ℂ) 1) := by
  rintro ⟨-, -, -, -, ⟨r, hr, ⟨H⟩⟩, -⟩
  have hmem : ∀ (t : I) (z : Circle), (1 - (t : ℝ)) • (z : ℂ) ∈ closedBall (0 : ℂ) 2 := by
    intro t z
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [t.2.2])]
    linarith [t.2.1]
  let S : C(I × Circle, Circle) :=
    ⟨fun p => ⟨(r ⟨(1 - (p.1 : ℝ)) • (p.2 : ℂ), hmem _ _⟩ : ℂ), hr _⟩, by
      apply Continuous.subtype_mk
      fun_prop⟩
  have h0 : ∀ z : Circle, S (0, z) = z := fun z => by
    have hz : (⟨(z : ℂ), mem_closedBall_zero_iff.2 ((Circle.norm_coe z).le.trans one_le_two)⟩ : closedBall (0 : ℂ) 2) ∈
        (Subtype.val ⁻¹' sphere (0 : ℂ) 1 : Set (closedBall (0 : ℂ) 2)) :=
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
    have e := (H.apply_one _).symm.trans (H.eq_fst 1 hz)
    refine Circle.ext ?_
    show (r ⟨(1 - ((0 : I) : ℝ)) • (z : ℂ), _⟩ : ℂ) = z
    simpa using congrArg Subtype.val e
  refine Circle.not_nullhomotopic_id ⟨S (1, 1), ⟨?_⟩⟩
  exact
    { toContinuousMap := S
      map_zero_left := h0
      map_one_left := fun z =>
        Circle.ext (congrArg (fun x => (r x : ℂ)) (Subtype.ext (by simp))) }

/-- A disc is no regular neighbourhood of a point of its boundary circle. -/
theorem not_isRegularNeighbourhood_boundary_point :
    ¬ IsRegularNeighbourhood (closedBall (0 : ℂ) 1) {1} := by
  rintro ⟨-, h, -⟩
  rw [interior_closedBall _ one_ne_zero] at h
  simpa using h rfl

/-- The whole plane is no regular neighbourhood of a point: it is not compact. -/
theorem not_isRegularNeighbourhood_plane :
    ¬ IsRegularNeighbourhood (univ : Set ℂ) {0} := fun h =>
  noncompact_univ ℂ h.1

/-- Two discs that touch are no regular neighbourhood of the centre of one of them, although they
deformation retract onto it: their frontier is no union of disjoint curves. -/
theorem not_isRegularNeighbourhood_twoDiscs :
    ¬ IsRegularNeighbourhood twoDiscs {-1} := fun h =>
  not_disjoint_curves_twoDiscs h.2.2.2.1

/-- A segment of the line is no regular neighbourhood of its midpoint: its frontier is two
points. -/
theorem not_isRegularNeighbourhood_segment :
    ¬ IsRegularNeighbourhood (Icc (-1 : ℝ) 1) {0} := by
  rintro ⟨-, -, -, ⟨n, b, hb, -, he⟩, -⟩
  rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at he
  have h1 : (1 : ℝ) ∈ ⋃ i, b i := by rw [← he]; simp
  obtain ⟨i, -⟩ := mem_iUnion.1 h1
  exact not_isSimpleClosedCurve_real _ (hb i)

/-- The closed disc is no regular neighbourhood of its centre in itself: it is bounded by its
circle, which a regular neighbourhood may not reach. -/
theorem not_isRegularNeighbourhood_univ_disc :
    ¬ IsRegularNeighbourhood (univ : Set (closedBall (0 : ℂ) 1))
      {⟨0, mem_closedBall_self zero_le_one⟩} := fun h =>
  not_isPlanarAt_of_mem_closure_compl (A := closedBall (0 : ℂ) 1) (a := (1 : ℂ)) (by simp)
    (isPlanarAt_complex 1) (by rw [closure_compl, interior_closedBall _ one_ne_zero]; simp)
    (h.2.2.2.2.2 ⟨1, by simp⟩ (mem_univ _))

/-- In the closed upper half-plane a disc that touches the boundary is no regular neighbourhood of
its centre. -/
theorem not_isRegularNeighbourhood_touching :
    ¬ IsRegularNeighbourhood {p : {z : ℂ | 0 ≤ z.im} | ‖(p : ℂ) - Complex.I‖ ≤ 1}
      {⟨Complex.I, by simp⟩} := fun h =>
  not_isPlanarAt_of_mem_closure_compl (A := {z : ℂ | 0 ≤ z.im}) (a := (0 : ℂ)) (by simp)
    (isPlanarAt_complex 0) (by
      rw [show {z : ℂ | 0 ≤ z.im}ᶜ = {z : ℂ | z.im < 0} by ext; simp, Complex.closure_setOfPred_im_lt]
      simp)
    (h.2.2.2.2.2 ⟨0, by simp⟩ (by simp))

/-- The frontier is the boundary of the neighbourhood as a surface: the points with no
neighbourhood in it homeomorphic to an open set of the plane. -/
theorem isRegularNeighbourhood_boundary [T2Space X] {N K : Set X}
    (h : IsRegularNeighbourhood N K) :
    Subtype.val '' {x : N | ¬ IsPlanarAt x} = frontier N :=
  image_not_isPlanarAt_eq_frontier h.1.isClosed h.2.2.2.2.2

/-- The set surrounded lies in the neighbourhood and off its frontier, and it is nonempty when
the neighbourhood is. -/
theorem isRegularNeighbourhood_properties {N K : Set X} (h : IsRegularNeighbourhood N K) :
    K ⊆ N ∧ Disjoint K (frontier N) ∧ (N.Nonempty → K.Nonempty) := by
  obtain ⟨-, hK, -, -, ⟨r, hr, -⟩, -⟩ := h
  refine ⟨hK.trans interior_subset, disjoint_left.2 fun x hx hf => hf.2 (hK hx), ?_⟩
  rintro ⟨x, hx⟩
  exact ⟨_, hr ⟨x, hx⟩⟩

/-- A regular neighbourhood is closed, even where two points of the surface have no disjoint
neighbourhoods. -/
theorem isRegularNeighbourhood_isClosed {N K : Set X} (h : IsRegularNeighbourhood N K) :
    IsClosed N :=
  closure_eq_iff_isClosed.1 (h.2.2.1 ▸ closure_closure)

/-- Homeomorphisms carry regular neighbourhoods to regular neighbourhoods. -/
theorem isRegularNeighbourhood_image {N K : Set X} (h : IsRegularNeighbourhood N K) (e : X ≃ₜ Y) :
    IsRegularNeighbourhood (e '' N) (e '' K) := by
  obtain ⟨hc, hK, hcl, ⟨n, b, hb, hd, hf⟩, ⟨r, hr, ⟨H⟩⟩, hp⟩ := h
  refine ⟨hc.image e.continuous, ?_, ?_, ⟨n, fun i => e '' b i, fun i => (hb i).image e.isEmbedding,
    fun i j hij => (disjoint_image_iff e.injective).2 (hd hij), ?_⟩, ?_,
    fun _ ⟨x, hx, hxy⟩ => hxy ▸ (isPlanarAt_homeomorph_iff e).2 (hp x hx)⟩
  · rw [← e.image_interior]
    exact image_mono hK
  · rw [← e.image_interior, ← e.image_closure, hcl]
  · rw [← e.image_frontier, hf, image_iUnion]
  let f : N ≃ₜ (e '' N : Set Y) := e.image N
  refine ⟨(f : C(N, _)).comp (r.comp (f.symm : C(_, N))), fun y => ⟨_, hr _, rfl⟩, ⟨?_⟩⟩
  exact
    { toContinuousMap := ⟨fun p => f (H (p.1, f.symm p.2)), by fun_prop⟩
      map_zero_left := fun y => by simp
      map_one_left := fun y => by simp
      prop' := fun t y hy => by
        obtain ⟨x, hx, hxy⟩ := hy
        have hmem : f.symm y ∈ (Subtype.val ⁻¹' K : Set N) := by
          show ((f.symm y : N) : X) ∈ K
          have : e (f.symm y : X) = (y : Y) := congrArg Subtype.val (f.apply_symm_apply y)
          rwa [e.injective (this.trans hxy.symm)]
        show f (H (t, f.symm y)) = y
        rw [H.eq_fst t hmem]
        exact f.apply_symm_apply y }

end Surface.RegularNeighbourhoodSanity
