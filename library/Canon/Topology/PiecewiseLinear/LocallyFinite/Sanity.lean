import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Lemmas.Checks.LocallyPLBall
import Canon.Lemmas.PiecewiseLinear.InfiniteComplexes
import Canon.Lemmas.PiecewiseLinear.LineTriangulation
import Canon.Lemmas.PiecewiseLinear.StarFinite
import Canon.Lemmas.SimplicialComplex.SignSubdivision
import Canon.Lemmas.SimplicialComplex.PLComposition
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Sanity
import Canon.Topology.PiecewiseLinear.PiecewiseLinearMap.Sanity
import Canon.Topology.PiecewiseLinear.Subdivision.Sanity
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for locally finite polyhedra and their triangulations

The weak topology is finer than that of a subset, equal to it for finite complexes and discrete
for a complex of points. A fan of infinitely many edges is not locally finite, is locally a
ball of no dimension and has no triangulation, as triangulated spaces are locally compact; the
integer line is locally finite, locally a `1`-ball, and triangulates the real line. The surface of
the octahedron is locally a `2`-ball and triangulates the sphere. Subdivisions, piecewise linear
homeomorphisms and their non-examples are on the unit interval.
-/

namespace Geometry.SimplicialComplex.LocallyFiniteSanity

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Polyhedra -/

/-- A point of the underlying space, as a point of the polyhedron. -/
def point (K : SimplicialComplex ℝ E) (z : E) (h : z ∈ K.space) : K.Polyhedron :=
  ⟨z, h⟩

/-- The inclusion of a polyhedron in the ambient space is continuous. -/
theorem continuous_val (K : SimplicialComplex ℝ E) :
    Continuous fun x : K.Polyhedron => (x.1 : E) :=
  continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 continuous_subtype_val

/-- Every simplex lies continuously in the polyhedron. -/
theorem continuous_simplex (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) :
    Continuous fun x : convexHull ℝ (s : Set E) =>
      point K x.1 (convexHull_subset_space hs x.2) :=
  Subdivision.Sanity.continuous_simplex K s hs

/-- A map out of a polyhedron is continuous when it is so on every simplex. -/
theorem continuous_of_forall_simplex {X : Type*} [TopologicalSpace X] (K : SimplicialComplex ℝ E)
    (f : K.Polyhedron → X)
    (hf : ∀ s (hs : s ∈ K.faces), Continuous fun x : convexHull ℝ (s : Set E) =>
      f ⟨x.1, convexHull_subset_space hs x.2⟩) : Continuous f :=
  Subdivision.Sanity.continuous_of_forall_simplex K f hf

/-- The polyhedron of a finite complex is the subset of the normed space. -/
theorem nonempty_homeomorph_space (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    ∃ e : K.Polyhedron ≃ₜ K.space, ∀ x, e x = x :=
  ⟨(Homeomorph.refl K.space).ofTopologyEq (Subdivision.Sanity.weakTopology_eq_of_finite K hK) rfl,
    fun x => Homeomorph.ofTopologyEq_apply _ _ _ x⟩

/-- The polyhedron of the complex of all points of a set of reals is discrete, whatever the
set. -/
theorem discreteTopology_realPoints (S : Set ℝ) :
    DiscreteTopology (realPoints S).Polyhedron :=
  ⟨Subdivision.Sanity.weakTopology_realPoints S⟩

/-! ### Local finiteness -/

/-- Finite complexes are locally finite. -/
theorem isStarFinite_of_finite (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    K.IsStarFinite :=
  fun _ _ => hK.subset fun _ hs => hs.1

/-- The complex of all points of an interval is locally finite though uncountable. -/
theorem isStarFinite_realPoints :
    (realPoints (Icc 0 1)).IsStarFinite ∧ ¬ (realPoints (Icc 0 1)).faces.Finite := by
  refine ⟨fun v _ => (finite_singleton ({v} : Finset ℝ)).subset ?_, fun h => ?_⟩
  · rintro s ⟨⟨x, -, rfl⟩, hv⟩
    rw [Finset.mem_singleton.1 hv]
    rfl
  · refine Icc_infinite (zero_lt_one' ℝ) ?_
    have : ((fun x : ℝ => ({x} : Finset ℝ)) '' Icc 0 1).Finite :=
      h.subset fun _ ⟨x, hx, hs⟩ => ⟨x, hx, hs.symm⟩
    exact this.of_finite_image fun x _ y _ hxy => Finset.singleton_inj.1 hxy

/-- The integer line is locally finite. -/
theorem isStarFinite_intLine : intLine.IsStarFinite :=
  IntLineTriangulation.isStarFinite

/-- The fan is not locally finite: its vertex `0` lies in infinitely many edges. -/
theorem not_isStarFinite_fan : ¬ fan.IsStarFinite := by
  intro h
  have h0 : (0 : ℝ × ℝ) ∈ fan.vertices :=
    ⟨Finset.singleton_nonempty _, 0, by simp⟩
  refine infinite_univ (α := ℕ) (((h 0 h0).preimage (f := fun n => ({0, fanEnd n} :
    Finset (ℝ × ℝ))) fun n _ m _ hnm => ?_).subset fun n _ =>
      ⟨pair_mem_faces_fan n, Finset.mem_insert_self _ _⟩)
  have : fanEnd n ∈ ({0, fanEnd m} : Finset (ℝ × ℝ)) := by
    rw [← show ({0, fanEnd n} : Finset (ℝ × ℝ)) = {0, fanEnd m} from hnm]
    simp
  simpa [fanEnd_ne_zero, fanEnd] using this

/-! ### Subdivisions -/

/-- Every complex subdivides itself. -/
theorem isSubdivisionOf_refl (K : SimplicialComplex ℝ E) : K.IsSubdivisionOf K :=
  ⟨rfl, fun s hs => ⟨s, hs, Subset.rfl⟩,
    fun _ ht => PiecewiseLinearMapSanity.finite_setOf_convexHull_subset K ht⟩

/-- The unit interval broken at its midpoint subdivides the unit interval. -/
theorem isSubdivisionOf_midpoint :
    (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one).IsSubdivisionOf
      (realSegment 0 1 zero_lt_one) :=
  ⟨(space_realBrokenSegment _ _).trans (space_realSegment _).symm,
    fun _ hs => ⟨{0, 1}, pair_mem_faces_realSegment _, fun _ hx =>
      (convexHull_coe_pair zero_le_one).ge (space_realBrokenSegment one_half_pos one_half_lt_one ▸
        convexHull_subset_space hs hx)⟩,
    fun _ _ => (finite_faces_realBrokenSegment _ _).subset fun _ hs => hs.1⟩

/-- A coarser complex is no subdivision: the edge `[0, 1]` lies in no simplex of the broken
interval. -/
theorem not_isSubdivisionOf_coarser :
    ¬ (realSegment 0 1 zero_lt_one).IsSubdivisionOf
      (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one) := by
  rintro ⟨-, h, -⟩
  obtain ⟨t, ht, hsub⟩ := h {0, 1} (pair_mem_faces_realSegment _)
  rw [convexHull_coe_pair zero_le_one] at hsub
  rcases ht.2 with h' | h'
  · have := convexHull_subset_Icc_of_subset_pair one_half_pos.le h' (hsub ⟨zero_le_one, le_rfl⟩)
    norm_num at this
  · have := convexHull_subset_Icc_of_subset_pair one_half_lt_one.le h' (hsub ⟨le_rfl, zero_le_one⟩)
    norm_num at this

/-- A complex with a different underlying space is no subdivision: a point of the interval does
not subdivide it. -/
theorem not_isSubdivisionOf_point :
    ¬ (realPoints {0}).IsSubdivisionOf (realSegment 0 1 zero_lt_one) := by
  rintro ⟨h, -, -⟩
  rw [space_realPoints, space_realSegment] at h
  have : (1 : ℝ) ∈ ({0} : Set ℝ) := h.ge ⟨zero_le_one, le_rfl⟩
  norm_num at this

/-- All the points of the unit interval do not subdivide it. -/
theorem not_isSubdivisionOf_points :
    ¬ (realPoints (Icc 0 1)).IsSubdivisionOf (realSegment 0 1 zero_lt_one) := by
  rintro ⟨-, -, h⟩
  refine isStarFinite_realPoints.2 ((h {0, 1} (pair_mem_faces_realSegment _)).subset ?_)
  rintro s hs
  refine ⟨hs, ?_⟩
  rw [convexHull_coe_pair zero_le_one]
  exact (convexHull_subset_space hs).trans (space_realPoints _).le

/-- A subdivision is piecewise linearly homeomorphic to the complex by the identity. -/
theorem isPLHomeomorphism_of_isSubdivisionOf {K' K : SimplicialComplex ℝ E}
    (h : K'.IsSubdivisionOf K) : IsPLHomeomorphism (Equiv.setCongr h.1) := by
  refine ⟨PiecewiseLinearMapSanity.isPiecewiseLinear_of_isSimplexwiseLinear
    ((PiecewiseLinearMapSanity.isSimplexwiseLinear_setCongr_iff h.1).2 h.2.1),
    K', h.1, (PiecewiseLinearMapSanity.isSimplexwiseLinear_setCongr_iff h.1).2 h.2.1, h.2.2,
    fun s hs => ⟨s, hs, AffineMap.id ℝ E, fun x hx => ⟨rfl, hx⟩⟩⟩

/-- A subdivision by the identity in the sense of `Geometry.SimplicialComplex.Subdivision`, of
a finite complex, is one in this sense, and conversely a finite one gives such a subdivision. -/
theorem isSubdivisionOf_iff_exists_subdivision {K' K : SimplicialComplex ℝ E}
    (hK' : K'.faces.Finite) :
    K'.IsSubdivisionOf K ↔
      ∃ S : Subdivision K E, S.complex = K' ∧ ∀ x, (S.toHomeomorph x : E) = x := by
  constructor
  · rintro ⟨h, h', -⟩
    exact ⟨Subdivision.Sanity.ofSpaceEq h hK' h', rfl, fun _ => rfl⟩
  · rintro ⟨S, rfl, hS⟩
    exact ⟨(Subdivision.Sanity.space_eq_of_coe_eq S hS).1,
      (Subdivision.Sanity.space_eq_of_coe_eq S hS).2, fun _ _ => hK'.subset fun _ hs => hs.1⟩

/-! ### Piecewise linear homeomorphisms -/

/-- The identity is a piecewise linear homeomorphism. -/
theorem isPLHomeomorphism_refl (K : SimplicialComplex ℝ E) :
    IsPLHomeomorphism (Equiv.refl K.space) :=
  ⟨PiecewiseLinearMapSanity.isPiecewiseLinear_id K, PiecewiseLinearMapSanity.isPiecewiseLinear_id K⟩

/-- Inverses of piecewise linear homeomorphisms are piecewise linear homeomorphisms. -/
theorem isPLHomeomorphism_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {e : K.space ≃ L.space}
    (h : IsPLHomeomorphism e) : IsPLHomeomorphism e.symm :=
  ⟨h.2, h.1⟩

/-- Between finite complexes a piecewise linear homeomorphism is a piecewise linear equivalence
in the sense by which combinatorial balls and manifolds are defined. -/
theorem exists_plEquiv_of_isPLHomeomorphism {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {e : K.space ≃ L.space}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (h : IsPLHomeomorphism e) :
    ∃ f : PLEquiv K L, f.toEquiv = e :=
  ⟨⟨e, PiecewiseLinearMapSanity.isPLMap_of_isPiecewiseLinear hK h.1,
    PiecewiseLinearMapSanity.isPLMap_of_isPiecewiseLinear hL h.2⟩, rfl⟩

/-- Between finite complexes, a map that is piecewise linear into the ambient space of the
target is piecewise linear into the target: a finer subdivision goes simplexwise into it. -/
theorem isPiecewiseLinear_of_isPLMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (hL : L.faces.Finite)
    {f : K.space → L.space} (hf : K.IsPLMap fun x => (f x : F)) : K.IsPiecewiseLinear L f := by
  obtain ⟨hK, T, hT, hTK, hTf⟩ := hf
  choose! a ha using hTf
  obtain ⟨T', hT', hsp, href, himage⟩ := exists_subdivision_image_subset T hT K hK
    (fun _ => AffineMap.id ℝ E) fun s hs => by
      rintro _ ⟨x, hx, rfl⟩
      exact hTK.le (convexHull_subset_space hs hx)
  choose! r hr hrsub using href
  obtain ⟨T'', hT'', hsp', href', himage'⟩ := exists_subdivision_image_subset T' hT' L hL
    (fun s => a (r s)) fun s hs => by
      rintro _ ⟨x, hx, rfl⟩
      have hxT : x ∈ T.space := convexHull_subset_space (hr s hs) (hrsub s hs hx)
      exact ha (r s) (hr s hs) ⟨x, hTK.le hxT⟩ (hrsub s hs hx) ▸ (f ⟨x, hTK.le hxT⟩).2
  refine ⟨T'', hsp'.trans (hsp.trans hTK),
    (PiecewiseLinearMapSanity.isSimplexwiseLinear_setCongr_iff _).2 fun σ hσ => ?_,
    fun _ _ => hT''.subset fun s hs => hs.1, fun σ hσ => ?_⟩
  · obtain ⟨s, hs, hσs⟩ := href' σ hσ
    obtain ⟨t, ht, hst⟩ := himage s hs (r s) (hr s hs) (hrsub s hs)
    exact ⟨t, ht, hσs.trans fun x hx => hst ⟨x, hx, rfl⟩⟩
  · obtain ⟨s, hs, hσs⟩ := href' σ hσ
    obtain ⟨u, hu, hDu⟩ := himage' σ hσ s hs hσs
    exact ⟨u, hu, a (r s), fun x hx =>
      ⟨ha (r s) (hr s hs) _ (hrsub s hs (hσs hx)), hDu (mem_image_of_mem _ hx)⟩⟩

/-- For finite complexes, the piecewise linear homeomorphisms are exactly the piecewise linear
equivalences by which combinatorial balls and spheres are defined. -/
theorem isPLHomeomorphism_iff_exists_plEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (hK : K.faces.Finite)
    (hL : L.faces.Finite) {e : K.space ≃ L.space} :
    IsPLHomeomorphism e ↔ ∃ f : PLEquiv K L, f.toEquiv = e := by
  refine ⟨exists_plEquiv_of_isPLHomeomorphism hK hL, ?_⟩
  rintro ⟨f, rfl⟩
  exact ⟨isPiecewiseLinear_of_isPLMap hL f.isPLMap_toFun,
    isPiecewiseLinear_of_isPLMap hK f.isPLMap_invFun⟩

/-- Piecewise linear homeomorphisms of finite complexes compose. -/
theorem isPLHomeomorphism_trans {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {M : SimplicialComplex ℝ G} (hK : K.faces.Finite)
    (hL : L.faces.Finite) (hM : M.faces.Finite) {e : K.space ≃ L.space} {f : L.space ≃ M.space}
    (he : IsPLHomeomorphism e) (hf : IsPLHomeomorphism f) : IsPLHomeomorphism (e.trans f) :=
  ⟨PiecewiseLinearMapSanity.isPiecewiseLinear_comp hK hL he.1 hf.1,
    PiecewiseLinearMapSanity.isPiecewiseLinear_comp hM hL hf.2 he.2⟩

/-- The squaring map of the unit interval is no piecewise linear homeomorphism. -/
theorem not_isPLHomeomorphism_sq : ¬ IsPLHomeomorphism realSegmentSq.toEquiv :=
  fun h => PiecewiseLinearMapSanity.not_isPiecewiseLinear_sq _ coe_realSegmentSq h.1

/-- The identity from the complex of the points of the unit interval to the interval is piecewise
linear one way only. -/
theorem not_isPLHomeomorphism_points :
    let e : (realPoints (Icc (0 : ℝ) 1)).space ≃ (realSegment 0 1 zero_lt_one).space :=
      Equiv.setCongr ((space_realPoints _).trans (space_realSegment _).symm)
    (realPoints (Icc (0 : ℝ) 1)).IsPiecewiseLinear (realSegment 0 1 zero_lt_one) e ∧
      ¬ IsPLHomeomorphism e := by
  intro e
  refine ⟨PiecewiseLinearMapSanity.isPiecewiseLinear_of_isSimplexwiseLinear fun s hs => ?_, ?_⟩
  · exact ⟨{0, 1}, pair_mem_faces_realSegment _, AffineMap.id ℝ ℝ, fun x _ => ⟨rfl,
      (convexHull_coe_pair zero_le_one).ge ((space_realPoints _).le x.2)⟩⟩
  · rintro ⟨-, T, h, -, h2, h3⟩
    obtain ⟨s, hs, p, hp, q, hq, hpq⟩ := PiecewiseLinearMapSanity.exists_ne_of_space_eq_Icc
      (h.trans (space_realSegment zero_lt_one)) (h2 {0, 1} (pair_mem_faces_realSegment zero_lt_one))
    obtain ⟨t, ⟨y, -, rfl⟩, a, ha⟩ := h3 s hs
    have key : ∀ x : ℝ, x ∈ convexHull ℝ (s : Set ℝ) → x = y := fun x hx => by
      have h4 := ha ⟨x, convexHull_subset_space hs hx⟩ hx
      rw [← h4.1, Finset.coe_singleton, convexHull_singleton] at h4
      exact h4.2
    exact hpq ((key p (subset_convexHull ℝ _ hp)).trans (key q (subset_convexHull ℝ _ hq)).symm)

/-- A piecewise linear homeomorphism is a homeomorphism of the polyhedra: it and its inverse are
continuous for the weak topologies. -/
theorem exists_homeomorph_of_isPLHomeomorphism {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {e : K.space ≃ L.space}
    (h : IsPLHomeomorphism e) :
    ∃ f : K.Polyhedron ≃ₜ L.Polyhedron, ∀ x : K.space, (f x : L.space) = e x :=
  ⟨{  toEquiv := e
      continuous_toFun := PiecewiseLinearMapSanity.continuous_weakTopology_of_isPiecewiseLinear h.1
      continuous_invFun :=
        PiecewiseLinearMapSanity.continuous_weakTopology_of_isPiecewiseLinear h.2 }, fun _ => rfl⟩

/-! ### Locally PL balls -/

/-- Every segment of the line is a combinatorial `1`-ball. -/
theorem isCombinatorialBall_realSegment {a b : ℝ} (hab : a < b) :
    (realSegment a b hab).IsCombinatorialBall 1 := by
  let Φ : (Fin 2 →₀ ℝ) →ₗ[ℝ] ℝ := a • Finsupp.lapply 0 + b • Finsupp.lapply 1
  have hΦ : ∀ y : Fin 2 →₀ ℝ, Φ y = a * y 0 + b * y 1 := fun y => by simp [Φ]
  have hsum : ∀ y ∈ (stdSimplex 1).space, 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1 := by
    intro y hy
    obtain ⟨h0, h1⟩ := (BasicSanity.mem_space_stdSimplex 1 y).1 hy
    exact ⟨h0 0, h0 1, by simpa [Fin.sum_univ_two] using h1⟩
  obtain ⟨e, -⟩ := BasicSanity.exists_plEquiv_of_linearMap
    (K := stdSimplex 1) (L := realSegment a b hab)
    (BasicSanity.finite_faces_stdSimplex_and_boundary 1).1
    (finite_faces_realSegment hab) Φ (fun x hx y hy hxy => by
      obtain ⟨-, -, hx1⟩ := hsum x hx
      obtain ⟨-, -, hy1⟩ := hsum y hy
      rw [hΦ, hΦ] at hxy
      have h0 : x 0 = y 0 := by
        have : (a - b) * (x 0 - y 0) = 0 := by linear_combination hxy - b * hx1 + b * hy1
        simpa [sub_eq_zero, hab.ne] using this
      ext i
      fin_cases i
      · exact h0
      · change x 1 = y 1
        linarith) (by
      rw [space_realSegment]
      refine Subset.antisymm ?_ fun z hz => ?_
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨h0, h1, hs⟩ := hsum y hy
        rw [hΦ, show y 0 = 1 - y 1 by linarith]
        constructor
        · nlinarith [mul_nonneg h1 (sub_pos.2 hab).le]
        · nlinarith [mul_nonneg h0 (sub_pos.2 hab).le, show y 0 = 1 - y 1 by linarith]
      · refine ⟨Finsupp.single 0 ((b - z) / (b - a)) + Finsupp.single 1 ((z - a) / (b - a)),
          (BasicSanity.mem_space_stdSimplex 1 _).2 ⟨fun i => ?_, ?_⟩, ?_⟩
        · fin_cases i
          · simpa using div_nonneg (sub_nonneg.2 hz.2) (sub_pos.2 hab).le
          · simpa using div_nonneg (sub_nonneg.2 hz.1) (sub_pos.2 hab).le
        · simp [Fin.sum_univ_two]
          field_simp [(sub_pos.2 hab).ne']
          ring
        · rw [hΦ]
          simp
          field_simp [(sub_pos.2 hab).ne']
          ring)
  obtain ⟨e', -⟩ := BasicSanity.exists_plEquiv_symm e
  exact ⟨e'⟩

/-- The complex of any set of points of the line is locally a `0`-ball, for the weak
topology. -/
theorem isLocallyPLBall_realPoints (S : Set ℝ) : (realPoints S).IsLocallyPLBall 0 := by
  intro x
  have hx : (x.1 : ℝ) ∈ S := (space_realPoints S).le x.2
  refine ⟨realPoints {x.1}, (BasicSanity.isCombinatorialBall_zero_iff _).2
    ⟨x.1, ?_⟩, ?_, ?_⟩
  · ext s
    simp [realPoints]
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨{x.1}, ⟨x.1, hx, rfl⟩, Subset.rfl⟩
  · have := discreteTopology_realPoints S
    rw [nhds_discrete, mem_pure, mem_ofPred_eq, space_realPoints]
    rfl

/-- A combinatorial ball is locally a ball of its dimension, with boundary. -/
theorem isLocallyPLBall_of_isCombinatorialBall {K : SimplicialComplex ℝ E} {n : ℕ}
    (hK : K.IsCombinatorialBall n) : K.IsLocallyPLBall n :=
  fun _ => ⟨K, hK, fun s hs => ⟨s, hs, Subset.rfl⟩, univ_mem' fun y => y.2⟩

/-- In every dimension `n` the standard simplex of `ℝ ^ (n + 1)` is locally an `n`-ball. -/
theorem exists_isLocallyPLBall_stdSimplex (n : ℕ) :
    ∃ K : SimplicialComplex ℝ (Fin (n + 1) → ℝ),
      K.space = _root_.stdSimplex ℝ (Fin (n + 1)) ∧ K.IsLocallyPLBall n := by
  let Φ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n + 1))).toLinearMap
  have hΦ : Function.Injective Φ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n + 1))).injective
  let K := (stdSimplex n).imageOfAffineOnFaces Φ hΦ.injOn fun s _ w _ _ => by simp
  have hsp : K.space = Φ '' (stdSimplex n).space := space_imageOfAffineOnFaces _ _ _ _
  have hfin := (BasicSanity.finite_faces_stdSimplex_and_boundary n).1
  obtain ⟨e, -⟩ := BasicSanity.exists_plEquiv_of_linearMap hfin (hfin.image _) Φ hΦ.injOn hsp.symm
  obtain ⟨e', -⟩ := BasicSanity.exists_plEquiv_symm e
  refine ⟨K, hsp.trans (Subset.antisymm ?_ fun y hy => ?_),
    isLocallyPLBall_of_isCombinatorialBall ⟨e'⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (BasicSanity.mem_space_stdSimplex n y).1 hy
  · exact ⟨Finsupp.equivFunOnFinite.symm y, (BasicSanity.mem_space_stdSimplex n _).2 hy, rfl⟩

/-- A segment is locally a `1`-ball, with boundary. -/
theorem isLocallyPLBall_realSegment {a b : ℝ} (hab : a < b) :
    (realSegment a b hab).IsLocallyPLBall 1 :=
  isLocallyPLBall_of_isCombinatorialBall (isCombinatorialBall_realSegment hab)

/-- A segment is not locally a point. -/
theorem not_isLocallyPLBall_realSegment_zero :
    ¬ (realSegment 0 1 zero_lt_one).IsLocallyPLBall 0 := by
  intro h
  have h0 : (0 : ℝ) ∈ (realSegment 0 1 zero_lt_one).space := by simp [space_realSegment]
  obtain ⟨A, hA, -, hn⟩ := h ⟨0, h0⟩
  obtain ⟨c, hc⟩ := (BasicSanity.isCombinatorialBall_zero_iff A).1 hA
  have hspace : A.space ⊆ {c} := fun z hz => by
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz
    rw [hc, mem_singleton_iff] at hs
    simpa [hs] using hzs
  let γ : ℝ → (realSegment 0 1 zero_lt_one).Polyhedron := fun t =>
    ⟨(Set.projIcc 0 1 zero_le_one t).1, (space_realSegment _).ge (Set.projIcc 0 1 zero_le_one t).2⟩
  have hγ : Continuous γ := by
    obtain ⟨e, he⟩ := nonempty_homeomorph_space _ (finite_faces_realSegment zero_lt_one)
    have : Continuous fun t => e (γ t) := by
      simp only [he]
      exact (continuous_subtype_val.comp continuous_projIcc).subtype_mk _
    exact e.comp_continuous_iff.1 this
  have h00 : γ 0 = (⟨0, h0⟩ : (realSegment 0 1 zero_lt_one).space) := by simp [γ]; rfl
  have hm := hγ.continuousAt.preimage_mem_nhds (h00.symm ▸ hn)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hm
  have h1 := hspace (hball (Metric.mem_ball_self hδ))
  have h2 := hspace (hball (show min (δ / 2) 1 ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)))
  have hne : (γ (min (δ / 2) 1)).1 ≠ (γ 0).1 := by
    simp only [γ]
    rw [Set.projIcc_of_mem _ ⟨by positivity, min_le_right _ _⟩, Set.projIcc_left]
    exact (lt_min (half_pos hδ) one_pos).ne'
  exact hne ((mem_singleton_iff.1 h2).trans (mem_singleton_iff.1 h1).symm)

/-- The integer line is locally a `1`-ball, without being finite. -/
theorem isLocallyPLBall_intLine : intLine.IsLocallyPLBall 1 ∧ ¬ intLine.faces.Finite := by
  refine ⟨fun x => ?_, fun h => ?_⟩
  · set k : ℤ := ⌊(x.1 : ℝ)⌋ with hk
    refine ⟨realBrokenSegment ((k : ℝ) - 1) k (k + 1) (by linarith) (by linarith), ?_, ?_, ?_⟩
    · exact (BasicSanity.isCombinatorialBall_iff_of_space_eq
        (finite_faces_realBrokenSegment _ _) (finite_faces_realSegment _)
        ((space_realBrokenSegment _ _).trans (space_realSegment _).symm) 1).2
        (isCombinatorialBall_realSegment (show (k : ℝ) - 1 < k + 1 by linarith))
    · rintro s ⟨-, hs | hs⟩
      · refine ⟨{((k - 1 : ℤ) : ℝ), ((k - 1 : ℤ) : ℝ) + 1}, pair_mem_faces_intLine (k - 1), ?_⟩
        simpa using convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hs)
      · exact ⟨_, pair_mem_faces_intLine k, convexHull_mono (Finset.coe_subset.2 hs)⟩
    · rw [space_realBrokenSegment]
      exact (continuous_val intLine).continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (by linarith [Int.floor_le (x.1 : ℝ)]) (Int.lt_floor_add_one _))
  · refine infinite_univ (α := ℤ)
      ((h.preimage (f := fun k : ℤ => ({(k : ℝ)} : Finset ℝ)) ?_).subset fun k _ =>
        ⟨Finset.singleton_nonempty _, k, by simp⟩)
    intro k _ l _ hkl
    exact Int.cast_injective (Finset.singleton_inj.1 hkl)

/-- **Being locally a ball does not change under subdivision.** -/
theorem isLocallyPLBall_iff_of_isSubdivisionOf {K' K : SimplicialComplex ℝ E}
    (h : K'.IsSubdivisionOf K) (n : ℕ) : K'.IsLocallyPLBall n ↔ K.IsLocallyPLBall n := by
  obtain ⟨f, hf⟩ := exists_homeomorph_of_isPLHomeomorphism (isPLHomeomorphism_of_isSubdivisionOf h)
  have hval : ∀ y, (f y).1 = y.1 := fun y => congrArg Subtype.val (hf y)
  refine ⟨fun hK' x => ?_, fun hK x => ?_⟩
  · obtain ⟨A, hA, hAK, hn⟩ := hK' (f.symm x)
    refine ⟨A, hA, fun s hs => ?_, ?_⟩
    · obtain ⟨t, ht, hst⟩ := hAK s hs
      obtain ⟨u, hu, htu⟩ := h.2.1 t ht
      exact ⟨u, hu, hst.trans htu⟩
    · have := f.isOpenMap.image_mem_nhds hn
      rw [f.apply_symm_apply] at this
      refine Filter.mem_of_superset this ?_
      rintro _ ⟨y, hy, rfl⟩
      show (f y).1 ∈ A.space
      rw [hval]
      exact hy
  · obtain ⟨A, hA, hAK, hn⟩ := hK (f x)
    have hfin := BasicSanity.finite_faces_of_isCombinatorialBall_or_isCombinatorialSphere
      (Or.inl hA)
    choose! c hc hcsub using hAK
    -- the finitely many simplices of the subdivision in the carriers of the ball
    let S : SimplicialComplex ℝ E :=
      { faces := {σ ∈ K'.faces | ∃ s ∈ A.faces,
          convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (c s : Set E)}
        isRelLowerSet_faces := fun {σ} hσ => ⟨K'.nonempty_of_mem_faces hσ.1, fun τ hτ hne => by
          obtain ⟨s, hs, hσs⟩ := hσ.2
          exact ⟨K'.down_closed hσ.1 hτ hne, s, hs,
            (convexHull_mono (Finset.coe_subset.2 hτ)).trans hσs⟩⟩
        indep := fun hσ => K'.indep hσ.1
        inter_subset_convexHull := fun hσ hτ => K'.inter_subset_convexHull hσ.1 hτ.1 }
    have hS : S.faces.Finite := (hfin.biUnion fun s hs => h.2.2 (c s) (hc s hs)).subset
      fun σ ⟨hσ, s, hs, hσs⟩ => mem_biUnion hs ⟨hσ, hσs⟩
    have ha : ∀ s ∈ A.faces, AffineMap.id ℝ E '' convexHull ℝ (s : Set E) ⊆ S.space := by
      rintro s hs _ ⟨z, hz, rfl⟩
      obtain ⟨σ, hσ, hzσ, hσs⟩ :=
        PiecewiseLinearMapSanity.exists_face_subset_of_mem h.1 h.2.1 (hc s hs) (hcsub s hs hz)
      exact mem_space_iff.2 ⟨σ, ⟨hσ, s, hs, hσs⟩, hzσ⟩
    obtain ⟨A', hA', hsp, href, himage⟩ :=
      exists_subdivision_image_subset A hfin S hS (fun _ => AffineMap.id ℝ E) ha
    refine ⟨A', (BasicSanity.isCombinatorialBall_iff_of_space_eq hA' hfin hsp n).2 hA,
      fun σ hσ => ?_, ?_⟩
    · obtain ⟨s, hs, hσs⟩ := href σ hσ
      obtain ⟨u, hu, hσu⟩ := himage σ hσ s hs hσs
      exact ⟨u, hu.1, fun z hz => hσu ⟨z, hz, rfl⟩⟩
    · refine Filter.mem_of_superset (f.continuous.continuousAt.preimage_mem_nhds hn) fun y hy => ?_
      show y.1 ∈ A'.space
      rw [hsp, ← hval]
      exact hy

/-- All the points of an interval, a discrete polyhedron, are locally no `1`-ball, although the
interval has their underlying set. -/
theorem not_isLocallyPLBall_realPoints_one :
    ¬ (realPoints (Icc (0 : ℝ) 1)).IsLocallyPLBall 1 := by
  intro h
  obtain ⟨A, ⟨e⟩, hA, -⟩ := h ⟨0, (space_realPoints _).ge ⟨le_rfl, zero_le_one⟩⟩
  have hfin := BasicSanity.finite_faces_of_isCombinatorialBall_or_isCombinatorialSphere
    (Or.inl ⟨e⟩ : A.IsCombinatorialBall 1 ∨ A.IsCombinatorialSphere 1)
  have hsp : A.space.Finite := by
    refine (hfin.biUnion fun s hs => ?_).subset fun z hz =>
      (mem_space_iff.1 hz).elim fun s hs => mem_biUnion hs.1 hs.2
    obtain ⟨_, ⟨y, -, rfl⟩, hsub⟩ := hA s hs
    exact (finite_singleton y).subset (hsub.trans (by simp))
  obtain ⟨e₀⟩ := isCombinatorialBall_realSegment (zero_lt_one' ℝ)
  have := hsp.to_subtype
  have := Finite.of_equiv _ (e.toEquiv.trans e₀.toEquiv.symm)
  exact Icc_infinite (zero_lt_one' ℝ)
    (space_realSegment (zero_lt_one' ℝ) ▸ Set.finite_coe_iff.1 this)

/-- The fan is locally a ball of no dimension: no neighbourhood of `0` lies in finitely many
edges. -/
theorem not_isLocallyPLBall_fan (n : ℕ) : ¬ fan.IsLocallyPLBall n := by
  intro h
  have h0 : (0 : ℝ × ℝ) ∈ fan.space :=
    mem_space_iff.2 ⟨_, pair_mem_faces_fan 0, subset_convexHull ℝ _ (by simp)⟩
  obtain ⟨A, hA, hAK, hn⟩ := h ⟨0, h0⟩
  have hfin : A.faces.Finite :=
    BasicSanity.finite_faces_of_isCombinatorialBall_or_isCombinatorialSphere
      (Or.inl hA)
  choose! t ht htsub using hAK
  have hmeet : ∀ m : ℕ, ∃ s ∈ A.faces, fanEnd m ∈ t s := by
    intro m
    let γ : ℝ → fan.Polyhedron := fun u => point fan ((Set.projIcc 0 1 zero_le_one u).1 • fanEnd m)
      (mem_space_iff.2 ⟨_, pair_mem_faces_fan m,
        mem_convexHull_fanEdge.2 ⟨_, (Set.projIcc 0 1 zero_le_one u).2, rfl⟩⟩)
    have hγ : Continuous γ :=
      (continuous_simplex fan (pair_mem_faces_fan m)).comp
        (((continuous_subtype_val.comp continuous_projIcc).smul continuous_const).subtype_mk
          fun u => mem_convexHull_fanEdge.2 ⟨_, (Set.projIcc 0 1 zero_le_one u).2, rfl⟩)
    have h00 : γ 0 = (⟨0, h0⟩ : fan.space) := Subtype.ext (by simp [γ, point])
    have hm := hγ.continuousAt.preimage_mem_nhds (h00.symm ▸ hn)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hm
    have hu : min (δ / 2) 1 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hball hu)
    refine ⟨s, hs, ?_⟩
    obtain ⟨-, l, hl⟩ := ht s hs
    have hin := convexHull_mono (Finset.coe_subset.2 hl) (htsub s hs hxs)
    have hmem : (γ (min (δ / 2) 1)).1 ∈
        convexHull ℝ (({0, fanEnd m} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
      mem_convexHull_fanEdge.2 ⟨_, (Set.projIcc 0 1 zero_le_one _).2, rfl⟩
    have hne : (γ (min (δ / 2) 1)).1 ≠ 0 := by
      simp only [γ]
      rw [Set.projIcc_of_mem _ ⟨by positivity, min_le_right _ _⟩]
      exact smul_ne_zero (lt_min (half_pos hδ) one_pos).ne' (fanEnd_ne_zero m)
    obtain rfl : l = m := by
      by_contra hlm
      exact hne (eq_zero_of_mem_fanEdges hlm hin hmem)
    by_contra hnot
    have hsub : (t s : Set (ℝ × ℝ)) ⊆ {0} := fun z hz => by
      have hz' := hl (Finset.mem_coe.1 hz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · rfl
      · exact absurd (Finset.mem_coe.1 hz) hnot
    exact hne (convexHull_min hsub (convex_singleton 0) (htsub s hs hxs))
  refine infinite_univ (α := ℕ)
    (((hfin.biUnion fun s _ => (t s).finite_toSet).preimage (f := fanEnd) ?_).subset fun m _ => ?_)
  · intro m _ l _ hml
    exact Nat.cast_injective (R := ℝ) (congrArg Prod.snd hml)
  · obtain ⟨s, hs, hm⟩ := hmeet m
    exact mem_biUnion hs hm

/-! ### Triangulations -/

/-- The integer line triangulates the real line, which is not compact. -/
theorem exists_triangulation_real :
    ∃ T : SpaceTriangulation ℝ ℝ, T.complex = intLine ∧ ∀ x, (T.homeo x : ℝ) = x.1 :=
  ⟨IntLineTriangulation.triangulation (Homeomorph.refl ℝ), rfl, fun _ => rfl⟩

/-- A space with a locally finite triangulation is locally compact: every point has a compact
neighbourhood, the union of the finitely many simplices that touch one of its simplices. -/
theorem weaklyLocallyCompactSpace_of_triangulation {X : Type*} [TopologicalSpace X]
    (T : SpaceTriangulation X E) (hT : T.complex.IsStarFinite) :
    WeaklyLocallyCompactSpace X := by
  suffices WeaklyLocallyCompactSpace T.complex.Polyhedron from
    T.homeo.symm.isClosedEmbedding.weaklyLocallyCompactSpace
  refine ⟨fun x => ?_⟩
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 x.2
  have hF : {t ∈ T.complex.faces | ∃ v ∈ s, v ∈ t}.Finite :=
    (s.finite_toSet.biUnion fun v hv => hT v (mem_vertices.2
      ((T.complex.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v)))).subset
      fun t ⟨ht, v, hv, hvt⟩ => mem_biUnion hv ⟨ht, hvt⟩
  have := hF.to_subtype
  let U : Set T.complex.Polyhedron :=
    {y | ∀ t ∈ T.complex.faces, y.1 ∈ convexHull ℝ (t : Set E) → ∃ v ∈ s, v ∈ t}
  have hU : IsOpen U := by
    refine isOpen_iSup_iff.2 fun u => isOpen_coinduced.2 (isClosed_compl_iff.1 ?_)
    have hcl : IsClosed (⋃ r ∈ u.1.powerset.filter fun r => r.Nonempty ∧ ∀ v ∈ s, v ∉ r,
        (Subtype.val : convexHull ℝ (u.1 : Set E) → E) ⁻¹' convexHull ℝ (r : Set E)) :=
      isClosed_biUnion_finset fun r _ =>
        (r.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val
    convert hcl using 1
    ext z
    change ¬ (∀ t ∈ T.complex.faces, (z : E) ∈ convexHull ℝ (t : Set E) → ∃ v ∈ s, v ∈ t) ↔ _
    simp only [mem_iUnion, mem_preimage, Finset.mem_filter, Finset.mem_powerset, not_forall,
      not_exists, not_and, exists_prop]
    constructor
    · rintro ⟨t, ht, hzt, hdis⟩
      have hz : (z : E) ∈ convexHull ℝ ((t ∩ u.1 : Finset E) : Set E) := by
        rw [Finset.coe_inter]
        exact T.complex.inter_subset_convexHull ht u.2 ⟨hzt, z.2⟩
      refine ⟨t ∩ u.1, ⟨Finset.inter_subset_right, ?_, fun v hv hvt =>
        hdis v hv (Finset.mem_inter.1 hvt).1⟩, hz⟩
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he] at hz
      simp at hz
    · rintro ⟨r, ⟨hru, hr, hdis⟩, hzr⟩
      exact ⟨r, (T.complex.isRelLowerSet_faces u.2).2 hru hr, hzr, hdis⟩
  have hx : x ∈ U := fun t ht hxt => by
    by_contra hdis
    have hz := T.complex.inter_subset_convexHull ht hs ⟨hxt, hxs⟩
    rw [← Finset.coe_inter, Finset.eq_empty_of_forall_notMem fun v hv =>
      hdis ⟨v, (Finset.mem_inter.1 hv).2, (Finset.mem_inter.1 hv).1⟩] at hz
    simp at hz
  refine ⟨⋃ t : {t ∈ T.complex.faces | ∃ v ∈ s, v ∈ t},
    range fun y : convexHull ℝ ((t.1 : Finset E) : Set E) =>
      point T.complex y.1 (convexHull_subset_space t.2.1 y.2),
    isCompact_iUnion fun t => ?_, Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => ?_⟩
  · have : CompactSpace (convexHull ℝ ((t.1 : Finset E) : Set E)) :=
      isCompact_iff_compactSpace.1 (t.1.finite_toSet.isCompact_convexHull ℝ)
    exact isCompact_range (continuous_simplex T.complex t.2.1)
  · obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 y.2
    exact mem_iUnion.2 ⟨⟨t, ht, hy t ht hyt⟩, ⟨y.1, hyt⟩, rfl⟩

/-- The fan triangulates its own polyhedron, which is not locally compact at `0`: a triangulation
need not be locally finite. -/
theorem exists_triangulation_fan :
    (∃ T : SpaceTriangulation fan.Polyhedron (ℝ × ℝ), ¬ T.complex.IsStarFinite) ∧
      ¬ WeaklyLocallyCompactSpace fan.Polyhedron := by
  refine ⟨⟨⟨fan, Homeomorph.refl _⟩, not_isStarFinite_fan⟩, fun _ => ?_⟩
  have h0 : (0 : ℝ × ℝ) ∈ fan.space :=
    mem_space_iff.2 ⟨_, pair_mem_faces_fan 0, subset_convexHull ℝ _ (by simp)⟩
  obtain ⟨C, hC, hn⟩ := exists_compact_mem_nhds (point fan 0 h0)
  have hmeet : ∀ m : ℕ, ∃ u : ℝ, 0 < u ∧
      u • fanEnd m ∈ convexHull ℝ (({0, fanEnd m} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ∧
      ∃ h : u • fanEnd m ∈ fan.space, point fan (u • fanEnd m) h ∈ C := by
    intro m
    let γ : ℝ → fan.Polyhedron := fun u => point fan ((Set.projIcc 0 1 zero_le_one u).1 • fanEnd m)
      (mem_space_iff.2 ⟨_, pair_mem_faces_fan m,
        mem_convexHull_fanEdge.2 ⟨_, (Set.projIcc 0 1 zero_le_one u).2, rfl⟩⟩)
    have hγ : Continuous γ :=
      (continuous_simplex fan (pair_mem_faces_fan m)).comp
        (((continuous_subtype_val.comp continuous_projIcc).smul continuous_const).subtype_mk
          fun u => mem_convexHull_fanEdge.2 ⟨_, (Set.projIcc 0 1 zero_le_one u).2, rfl⟩)
    have h00 : γ 0 = point fan 0 h0 := Subtype.ext (by simp [γ, point])
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.1 (hγ.continuousAt.preimage_mem_nhds (h00.symm ▸ hn))
    have hu : min (δ / 2) 1 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    refine ⟨(Set.projIcc 0 1 zero_le_one (min (δ / 2) 1)).1, ?_,
      mem_convexHull_fanEdge.2 ⟨_, (Set.projIcc 0 1 zero_le_one _).2, rfl⟩, _, hball hu⟩
    rw [Set.projIcc_of_mem _ ⟨by positivity, min_le_right _ _⟩]
    exact lt_min (half_pos hδ) one_pos
  choose u hu hedge hmem hp using hmeet
  let p : ℕ → fan.Polyhedron := fun m => point fan (u m • fanEnd m) (hmem m)
  have hinj : Function.Injective p := fun m l h => by
    have h' : u m • fanEnd m = u l • fanEnd l := congrArg Subtype.val h
    rw [fanEnd, fanEnd, Prod.smul_mk, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, mul_one,
      smul_eq_mul, mul_one, smul_eq_mul, smul_eq_mul] at h'
    rw [h'.1] at h'
    exact_mod_cast mul_left_cancel₀ (hu l).ne' h'.2
  have hclosed : ∀ A ⊆ range p, IsClosed A := fun A hA => by
    refine isOpen_compl_iff.1 (isOpen_iSup_iff.2 fun t => isOpen_coinduced.2 ?_)
    change IsOpen ((fun x : convexHull ℝ (t.1 : Set (ℝ × ℝ)) =>
      point fan x.1 (convexHull_subset_space t.2 x.2)) ⁻¹' Aᶜ)
    rw [preimage_compl, isOpen_compl_iff]
    obtain ⟨-, l, hl⟩ := t.2
    refine (Finite.subset (finite_singleton (p l).1)
      (image_subset_iff.2 fun z hz => ?_)).of_finite_image Subtype.val_injective.injOn |>.isClosed
    obtain ⟨m, hm⟩ := hA hz
    have hzm : (z : ℝ × ℝ) = u m • fanEnd m := congrArg Subtype.val hm.symm
    obtain rfl : l = m := by
      by_contra hlm
      exact smul_ne_zero (hu m).ne' (fanEnd_ne_zero m)
        (eq_zero_of_mem_fanEdges hlm (hzm ▸ convexHull_mono (Finset.coe_subset.2 hl) z.2)
          (hedge m))
    exact hzm
  have hdisc : DiscreteTopology (range p) := discreteTopology_iff_forall_isClosed.2 fun A =>
    isClosed_induced_iff.2 ⟨(Subtype.val '' A),
      hclosed _ (image_subset_range _ _ |>.trans Subtype.range_coe.subset),
      preimage_image_eq _ Subtype.val_injective⟩
  have hcpt : CompactSpace (range p) := isCompact_iff_compactSpace.1
    (hC.of_isClosed_subset (hclosed _ subset_rfl) (range_subset_iff.2 hp))
  exact infinite_range_of_injective hinj (Set.finite_coe_iff.1 finite_of_compact_of_discrete)

/-- A triangulation is locally finite exactly when the space is locally compact. -/
theorem isStarFinite_iff_weaklyLocallyCompactSpace {X : Type*} [TopologicalSpace X]
    (T : SpaceTriangulation X E) : T.complex.IsStarFinite ↔ WeaklyLocallyCompactSpace X :=
  ⟨weaklyLocallyCompactSpace_of_triangulation T, fun _ => T.isStarFinite⟩

/-- So every triangulation of a manifold, here of the line, is locally finite. -/
theorem isStarFinite_of_triangulation_real (T : SpaceTriangulation ℝ E) :
    T.complex.IsStarFinite :=
  T.isStarFinite

/-- Triangulations see the weak topology: the points of an interval triangulate no interval. -/
theorem not_exists_triangulation_realPoints :
    ¬ ∃ T : SpaceTriangulation (Icc (0 : ℝ) 1) ℝ, T.complex = realPoints (Icc 0 1) := by
  rintro ⟨T, hT⟩
  have h : DiscreteTopology T.complex.Polyhedron := by
    rw [hT]
    exact discreteTopology_realPoints _
  have : DiscreteTopology (Icc (0 : ℝ) 1) := T.homeo.symm.isEmbedding.discreteTopology
  have : Finite (Icc (0 : ℝ) 1) := finite_of_compact_of_discrete
  exact Icc_infinite (zero_lt_one' ℝ) (Set.finite_coe_iff.1 this)

/-- Only Hausdorff spaces have triangulations: the Sierpiński space has none. -/
theorem isEmpty_triangulation_sierpinski : IsEmpty (SpaceTriangulation Prop E) := by
  refine ⟨fun T => ?_⟩
  have : T2Space T.complex.Polyhedron :=
    T2Space.of_injective_continuous (f := fun x : T.complex.Polyhedron => x.1)
      Subtype.val_injective (continuous_val _)
  have : T1Space Prop := T.homeo.t1Space
  have ho : IsOpen ({True}ᶜ : Set Prop) := isClosed_singleton.isOpen_compl
  have hu : ({True}ᶜ : Set Prop) ∈ 𝓝 False := ho.mem_nhds fun h => cast h.symm trivial
  rw [nhds_false, mem_top] at hu
  exact (hu.ge (mem_univ True)) rfl

/-! ### The octahedron -/

/-- A vertex `±e i` of the octahedron. -/
noncomputable def octVertex (i : Fin 3) (b : Bool) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i (if b then 1 else -1)

/-- The sign of a vertex. -/
def octSign (b : Bool) : ℝ := if b then 1 else -1

/-- The coordinates of a vertex. -/
theorem octVertex_apply (i j : Fin 3) (b : Bool) :
    octVertex i b j = if j = i then octSign b else 0 := by
  simp [octVertex, octSign, PiLp.single_apply]

/-- The three vertices in one octant span a plane. -/
theorem affineIndependent_octVertex (ε : Fin 3 → Bool) :
    AffineIndependent ℝ fun i => octVertex i (ε i) := by
  rw [affineIndependent_iff]
  intro t w _ h j hj
  have hj' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x j) h
  have hne : octSign (ε j) ≠ 0 := by cases ε j <;> norm_num [octSign]
  simpa [octVertex_apply, hj, hne] using hj'

/-- A point of a simplex of the octahedron has coordinates of total size `1`, and the vertices
of its non-zero coordinates belong to the simplex. -/
theorem coord_of_mem_convexHull_oct {ε : Fin 3 → Bool} {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : s ⊆ range fun i => octVertex i (ε i)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ convexHull ℝ s) :
    ∑ i, |x i| = 1 ∧ ∀ i, (0 < x i → octVertex i true ∈ s) ∧ (x i < 0 → octVertex i false ∈ s) := by
  classical
  have key : x ∈ {y : EuclideanSpace ℝ (Fin 3) | ∑ i, octSign (ε i) * y i = 1 ∧
      ∀ i, 0 ≤ octSign (ε i) * y i ∧ (octVertex i (ε i) ∉ s → y i = 0)} := by
    refine convexHull_min ?_ ?_ hx
    · intro v hv
      obtain ⟨j, rfl⟩ := hs hv
      refine ⟨?_, fun i => ⟨?_, fun hi => ?_⟩⟩
      · rw [Finset.sum_eq_single j (fun i _ hi => by simp [octVertex_apply, hi]) (by simp)]
        cases hj : ε j <;> norm_num [octVertex_apply, octSign, hj]
      · rcases eq_or_ne i j with rfl | hij
        · cases hi : ε i <;> norm_num [octVertex_apply, octSign, hi]
        · simp [octVertex_apply, hij]
      · rcases eq_or_ne i j with rfl | hij
        · exact absurd hv hi
        · simp [octVertex_apply, hij]
    · intro y hy z hz a b ha hb hab
      refine ⟨?_, fun i => ⟨?_, fun hi => ?_⟩⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum, hy.1, hz.1, mul_one, hab]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, mul_left_comm _ a,
          mul_left_comm _ b]
        exact add_nonneg (mul_nonneg ha (hy.2 i).1) (mul_nonneg hb (hz.2 i).1)
      · simp [(hy.2 i).2 hi, (hz.2 i).2 hi]
  have habs : ∀ i, |x i| = octSign (ε i) * x i := by
    intro i
    have := (key.2 i).1
    revert this
    cases ε i <;> simp [octSign]
  refine ⟨(Finset.sum_congr rfl fun i _ => habs i).trans key.1, fun i => ?_⟩
  have h0 := (key.2 i).1
  constructor <;> intro h <;> by_contra hm <;> cases hε : ε i <;> rw [hε] at h0 <;>
    simp [octSign] at h0
  all_goals
    first
      | linarith
      | exact h.ne' ((key.2 i).2 (hε ▸ hm))
      | exact h.ne ((key.2 i).2 (hε ▸ hm))

/-- A point whose coordinates have total size `1` is a convex combination of the vertices of its
non-zero coordinates. -/
theorem mem_convexHull_oct {s : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∑ i, |x i| = 1)
    (h : ∀ i, (0 < x i → octVertex i true ∈ s) ∧ (x i < 0 → octVertex i false ∈ s)) :
    x ∈ convexHull ℝ s := by
  classical
  have hsum : x = ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0),
      |x i| • octVertex i (decide (0 < x i)) := by
    ext j
    rw [Finset.sum_filter]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j
      (fun i _ hi => by split_ifs <;> simp [octVertex_apply, hi.symm]) (by simp)]
    rcases lt_trichotomy (x j) 0 with hj | hj | hj
    · simp [octVertex_apply, octSign, hj.ne, not_lt.2 hj.le, abs_of_neg hj]
    · simp [hj]
    · simp [octVertex_apply, octSign, hj.ne', hj, abs_of_pos hj]
  rw [hsum]
  refine (convex_convexHull ℝ s).sum_mem (fun i _ => abs_nonneg _) ?_ fun i hi => ?_
  · rw [← hx]
    exact Finset.sum_filter_of_ne fun i _ hi => fun h0 => hi (by simp [h0])
  · refine subset_convexHull ℝ s ?_
    rcases lt_or_gt_of_ne (Finset.mem_filter.1 hi).2 with hneg | hpos
    · simpa [not_lt.2 hneg.le] using (h i).2 hneg
    · simpa [hpos] using (h i).1 hpos

/-- The surface of the octahedron: the simplices are the sets of vertices in one octant. -/
noncomputable def octahedron : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) where
  faces := {s | s.Nonempty ∧
    ∃ ε : Fin 3 → Bool, (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ range fun i => octVertex i (ε i)}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => (Finset.coe_subset.2 hts).trans h⟩⟩
  indep := fun ⟨_, ε, hε⟩ => (affineIndependent_octVertex ε).range.mono hε
  inter_subset_convexHull := by
    rintro s t ⟨-, ε, hs⟩ ⟨-, δ, ht⟩ x hx
    obtain ⟨h1, h2⟩ := coord_of_mem_convexHull_oct hs hx.1
    obtain ⟨-, h3⟩ := coord_of_mem_convexHull_oct ht hx.2
    exact mem_convexHull_oct h1
      fun i => ⟨fun h => ⟨(h2 i).1 h, (h3 i).1 h⟩, fun h => ⟨(h2 i).2 h, (h3 i).2 h⟩⟩

/-- The surface of the octahedron is the unit sphere of the sum of the sizes of the coordinates. -/
theorem mem_space_octahedron {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ octahedron.space ↔ ∑ i, |x i| = 1 := by
  classical
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, ⟨-, ε, hs⟩, hx⟩
    exact (coord_of_mem_convexHull_oct hs hx).1
  · intro hx
    refine ⟨Finset.univ.image fun i => octVertex i (decide (0 ≤ x i)),
      ⟨by simp, fun i => decide (0 ≤ x i), by simp⟩,
      mem_convexHull_oct hx fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, by simp [h.le]⟩)
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, by simp [not_le.2 h]⟩)

/-- The octahedron has finitely many simplices. -/
theorem finite_faces_octahedron : octahedron.faces.Finite := by
  classical
  refine (Finset.finite_toSet (Finset.univ.image fun p : Fin 3 × Bool =>
    octVertex p.1 p.2).powerset).subset ?_
  rintro s ⟨-, ε, hs⟩
  refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun v hv => ?_)
  obtain ⟨i, rfl⟩ := hs hv
  exact Finset.mem_image.2 ⟨(i, ε i), Finset.mem_univ _, rfl⟩

/-- The surface of the octahedron is locally a disc: near a point where one coordinate is not
zero, the other two determine it. -/
theorem isLocallyPLBall_octahedron : octahedron.IsLocallyPLBall 2 := by
  classical
  rw [Checks.LocallyPLBall.isLocallyPLBall_iff]
  intro x
  have hsum : ∀ (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      ∑ j, |z j| = |z i| + |z (i + 1)| + |z (i + 2)| := by
    intro z i
    rw [Fin.sum_univ_three]
    fin_cases i
    · rfl
    · show |z 0| + |z 1| + |z 2| = |z 1| + |z 2| + |z 0|
      ring
    · show |z 0| + |z 1| + |z 2| = |z 2| + |z 0| + |z 1|
      ring
  obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := by
    by_contra! h
    simpa [h] using mem_space_octahedron.1 x.2
  have hx := (hsum x.1 i).symm.trans (mem_space_octahedron.1 x.2)
  obtain ⟨s, hs, hsx⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 < s * x.1 i := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨-1, by simp, by simpa using h⟩
    · exact ⟨1, by simp, by simpa using h⟩
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have hsabs : ∀ r : ℝ, 0 < s * r → s * |r| = r := by
    intro r hr
    have : |r| = s * r := by rw [← abs_of_pos hr, abs_mul, hs, one_mul]
    rw [this, ← mul_assoc, hss, one_mul]
  let c : ℝ := |x.1 i| / 4
  have hc : 0 < c := by positivity
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j => EuclideanSpace.single j 1
  let u : (Fin 3 →₀ ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (x.1 (i + 1)) +
    (c • (Finsupp.lapply 0 - Finsupp.lapply 2 : (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ)).toAffineMap
  let v : (Fin 3 →₀ ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (x.1 (i + 2)) +
    (c • (Finsupp.lapply 1 - Finsupp.lapply 2 : (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ)).toAffineMap
  have hu : ∀ y, u y = x.1 (i + 1) + c * (y 0 - y 2) := fun y => by simp [u]
  have hv : ∀ y, v y = x.1 (i + 2) + c * (y 1 - y 2) := fun y => by simp [v]
  let w : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun a b =>
    a • e (i + 1) + b • e (i + 2) + (s * (1 - |a| - |b|)) • e i
  have h01 : i + 1 ≠ i := by fin_cases i <;> decide
  have h02 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  have hw0 : ∀ a b, w a b i = s * (1 - |a| - |b|) := fun a b => by
    simp [w, e, h01.symm, h02.symm]
  have hw1 : ∀ a b, w a b (i + 1) = a := fun a b => by
    simp [w, e, h01, h12.symm]
  have hw2 : ∀ a b, w a b (i + 2) = b := fun a b => by
    simp [w, e, h02, h12]
  have hw : ∀ a b, |a| + |b| ≤ 1 → w a b ∈ octahedron.space := by
    intro a b hab
    rw [mem_space_octahedron, hsum _ i, hw0, hw1, hw2, abs_mul, hs, abs_of_nonneg (by linarith)]
    ring
  have hstd := BasicSanity.mem_space_stdSimplex 2
  have hsmall : ∀ y ∈ (stdSimplex 2).space, |u y| + |v y| ≤ 1 := by
    intro y hy
    obtain ⟨h0, h1⟩ := (hstd y).1 hy
    rw [Fin.sum_univ_three] at h1
    have key : ∀ p q : Fin 3, |c * (y p - y q)| ≤ c := by
      intro p q
      have h : ∀ r, y r ≤ 1 := fun r => by
        have := h0 0; have := h0 1; have := h0 2
        fin_cases r <;> simp <;> linarith
      rw [abs_mul, abs_of_pos hc]
      exact mul_le_of_le_one_right hc.le
        (abs_le.2 ⟨by linarith [h0 p, h q], by linarith [h p, h0 q]⟩)
    rw [hu, hv]
    have h1 := abs_add_le (x.1 (i + 1)) (c * (y 0 - y 2))
    have h2 := abs_add_le (x.1 (i + 2)) (c * (y 1 - y 2))
    have h3 : |x.1 i| = 4 * c := by simp only [c]; ring
    linarith [key 0 2, key 1 2]
  refine ⟨fun y => ⟨w (u y) (v y), hw _ _ (hsmall y y.2)⟩, ?_, ?_, ?_⟩
  · intro y z h
    have h' : w (u y) (v y) = w (u z) (v z) := congrArg Subtype.val h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p (i + 1)) h'
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p (i + 2)) h'
    simp only [hw1, hw2, hu, hv, add_right_inj, mul_right_inj' hc.ne'] at h1 h2
    have hy := ((hstd y).1 y.2).2
    have hz := ((hstd z).1 z.2).2
    rw [Fin.sum_univ_three] at hy hz
    refine Subtype.ext (Finsupp.ext fun j => ?_)
    fin_cases j <;> simp <;> linarith
  · refine Checks.LocallyPLBall.isPiecewiseLinear_of_isPLMap finite_faces_octahedron
      (fun t ht => ⟨t, ht, Subset.rfl⟩) (fun y => hw _ _ (hsmall y y.2)) ?_
    obtain ⟨T, hT, hTK, -, hsign⟩ := exists_subdivision_sign_of_finite (stdSimplex 2)
      (BasicSanity.finite_faces_stdSimplex_and_boundary 2).1 (L := {u, v}) (toFinite _)
    have habs : ∀ t ∈ T.faces, ∀ ℓ ∈ ({u, v} : Set ((Fin 3 →₀ ℝ) →ᵃ[ℝ] ℝ)), ∃ α : ℝ,
        ∀ y ∈ convexHull ℝ (t : Set (Fin 3 →₀ ℝ)), |ℓ y| = α * ℓ y := by
      intro t ht ℓ hℓ
      rcases hsign t ht ℓ hℓ with h | h
      · exact ⟨1, fun y hy => by rw [abs_of_nonneg (h y hy), one_mul]⟩
      · exact ⟨-1, fun y hy => by rw [abs_of_nonpos (h y hy), neg_one_mul]⟩
    refine ⟨(BasicSanity.finite_faces_stdSimplex_and_boundary 2).1, T, hT, hTK, fun t ht => ?_⟩
    obtain ⟨α, hα⟩ := habs t ht u (by simp)
    obtain ⟨β, hβ⟩ := habs t ht v (by simp)
    refine ⟨(LinearMap.toSpanSingleton ℝ _ (e (i + 1))).toAffineMap.comp u +
      (LinearMap.toSpanSingleton ℝ _ (e (i + 2))).toAffineMap.comp v +
      (LinearMap.toSpanSingleton ℝ _ (s • e i)).toAffineMap.comp
        (AffineMap.const ℝ _ 1 - α • u - β • v), fun y hy => ?_⟩
    simp only [w, hα _ hy, hβ _ hy, AffineMap.coe_add, AffineMap.coe_comp, AffineMap.coe_sub,
      AffineMap.coe_smul, AffineMap.coe_const, LinearMap.coe_toAffineMap, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Function.comp_apply, Function.const_apply,
      LinearMap.toSpanSingleton_apply, smul_eq_mul]
    module
  · have hcont : Continuous fun z : octahedron.Polyhedron => (z.1 : EuclideanSpace ℝ (Fin 3)) :=
      continuous_val _
    have hco : ∀ j, Continuous fun z : octahedron.Polyhedron => z.1 j := fun j =>
      (PiLp.continuous_apply 2 _ j).comp hcont
    have h0 : ∀ᶠ z : octahedron.Polyhedron in 𝓝 x, 0 < s * z.1 i :=
      (continuous_const.mul (hco i)).continuousAt.eventually (lt_mem_nhds hsx)
    have hj : ∀ j, ∀ᶠ z : octahedron.Polyhedron in 𝓝 x, |z.1 j - x.1 j| < c / 3 := fun j =>
      ((hco j).sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (by simpa using hc))
    filter_upwards [h0, hj (i + 1), hj (i + 2)] with z hz0 hz1 hz2
    set a := (z.1 (i + 1) - x.1 (i + 1)) / c with ha
    set b := (z.1 (i + 2) - x.1 (i + 2)) / c with hb
    have ha' : |a| < 1 / 3 := by
      rw [ha, abs_div, abs_of_pos hc, div_lt_iff₀ hc]; linarith
    have hb' : |b| < 1 / 3 := by
      rw [hb, abs_div, abs_of_pos hc, div_lt_iff₀ hc]; linarith
    rw [abs_lt] at ha' hb'
    let y : Fin 3 →₀ ℝ := Finsupp.single 0 (a + (1 - a - b) / 3) +
      Finsupp.single 1 (b + (1 - a - b) / 3) + Finsupp.single 2 ((1 - a - b) / 3)
    have hy0 : y 0 = a + (1 - a - b) / 3 := by simp [y]
    have hy1 : y 1 = b + (1 - a - b) / 3 := by simp [y]
    have hy2 : y 2 = (1 - a - b) / 3 := by simp [y]
    have hy : y ∈ (stdSimplex 2).space := by
      refine (hstd y).2 ⟨fun j => ?_, ?_⟩
      · fin_cases j
        · show 0 ≤ y 0
          rw [hy0]; linarith
        · show 0 ≤ y 1
          rw [hy1]; linarith
        · show 0 ≤ y 2
          rw [hy2]; linarith
      · rw [Fin.sum_univ_three, hy0, hy1, hy2]; ring
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    have hua : u y = z.1 (i + 1) := by
      rw [hu, hy0, hy2, add_sub_cancel_right, ha]; field_simp; ring
    have hvb : v y = z.1 (i + 2) := by
      rw [hv, hy1, hy2, add_sub_cancel_right, hb]; field_simp; ring
    show w (u y) (v y) = z.1
    have hz := (hsum z.1 i).symm.trans (mem_space_octahedron.1 z.2)
    ext j
    have hj : j = i ∨ j = i + 1 ∨ j = i + 2 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · rw [hw0, hua, hvb, show 1 - |z.1 (j + 1)| - |z.1 (j + 2)| = |z.1 j| by linarith, hsabs _ hz0]
    · rw [hw1, hua]
    · rw [hw2, hvb]

/-- Radial projection: the octahedron is a triangulated `2`-sphere. -/
theorem exists_triangulation_sphere :
    ∃ T : SpaceTriangulation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (EuclideanSpace ℝ (Fin 3)),
      T.complex = octahedron ∧ ∀ x, (T.homeo x : EuclideanSpace ℝ (Fin 3)) = ‖x.1‖⁻¹ • x.1 := by
  obtain ⟨hc⟩ := nonempty_homeomorph_space octahedron finite_faces_octahedron
  have hne : ∀ x : octahedron.space, (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun x h => by
    simpa [h] using mem_space_octahedron.1 x.2
  have hcomp : CompactSpace octahedron.Polyhedron := by
    have : CompactSpace octahedron.space := isCompact_iff_compactSpace.1 <| by
      rw [SimplicialComplex.space]
      exact finite_faces_octahedron.isCompact_biUnion fun s _ =>
        s.finite_toSet.isCompact_convexHull ℝ
    exact hc.symm.compactSpace
  let f : octahedron.Polyhedron → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
    ⟨‖x.1‖⁻¹ • x.1, by simp [norm_smul, hne x]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h : ‖x.1‖⁻¹ • x.1 = ‖y.1‖⁻¹ • y.1 := congrArg Subtype.val hxy
      have hsum := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => ∑ i, |z i|) h
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, abs_inv, abs_norm,
        mem_space_octahedron.1 x.2, mem_space_octahedron.1 y.2, mul_one, inv_inj] at hsum
      rw [hsum] at h
      exact Subtype.ext
        (smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 (hne y))) h)
    · intro y
      have hy0 : (y.1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := ne_zero_of_mem_unit_sphere y
      have hS : 0 < ∑ i, |y.1 i| := by
        refine (Finset.sum_nonneg fun i _ => abs_nonneg _).lt_of_ne' fun h => hy0 ?_
        ext i
        simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h i
          (Finset.mem_univ i)
      refine ⟨⟨(∑ i, |y.1 i|)⁻¹ • y.1, mem_space_octahedron.2 ?_⟩, Subtype.ext ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
        rw [abs_of_pos (inv_pos.2 hS), inv_mul_cancel₀ hS.ne']
      · show ‖(∑ i, |y.1 i|)⁻¹ • y.1‖⁻¹ • (∑ i, |y.1 i|)⁻¹ • y.1 = y.1
        rw [norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_of_nonneg (inv_pos.2 hS).le,
          inv_inv, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
  have hcont : Continuous f := by
    have hv : Continuous fun x : octahedron.Polyhedron => (x.1 : EuclideanSpace ℝ (Fin 3)) :=
      continuous_val _
    exact ((hv.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul hv).subtype_mk _
  exact ⟨⟨octahedron,
    hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)⟩, rfl, fun _ => rfl⟩

end Geometry.SimplicialComplex.LocallyFiniteSanity
