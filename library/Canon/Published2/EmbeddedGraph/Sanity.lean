import Canon.Published2.EmbeddedGraph
import Canon.Surface.EmbeddedSphereGraph
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for graphs embedded in a surface

The equator of the sphere with two vertices is an embedded graph with two faces, the hemispheres,
each a closed 2-cell. A single vertex on the sphere is 2-cell embedded, though its face is no closed
2-cell; without a vertex the graph is not 2-cell embedded. Two edges that cross are no embedded
graph. The graphs in the sphere that the library describes by darts are embedded graphs, with the
same faces.
-/

namespace Published2.EmbeddedGraphTests

open EmbeddedGraph Set Metric Graph unitInterval

noncomputable section

/-! ### First properties -/

section General

variable {X : Type*} [TopologicalSpace X] {G : Graph X (Set X)}

/-- An edge of an embedded graph meets the vertices exactly in its ends. -/
theorem inter_vertexSet (h : IsEmbedded G) {e : Set X} {x y : X} (he : G.IsLink e x y) :
    e ∩ V(G) = {x, y} := by
  obtain ⟨γ, rfl, -, -⟩ := h.exists_path he
  ext z
  refine ⟨fun hz => h.eq_or_eq_of_mem he hz.2 hz.1, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨⟨0, γ.source⟩, he.left_mem⟩
  · exact ⟨⟨1, γ.target⟩, he.right_mem⟩

/-- The faces cover the complement of the graph. -/
theorem sUnion_faces (G : Graph X (Set X)) : ⋃₀ faces G = (carrier G)ᶜ := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, -, rfl⟩, hx⟩
    exact connectedComponentIn_subset _ _ hx
  · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

/-- A face is not empty. -/
theorem nonempty_of_mem_faces {F : Set X} (hF : F ∈ faces G) : F.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hF
  exact ⟨x, mem_connectedComponentIn hx⟩

/-- Two faces are disjoint. -/
theorem pairwiseDisjoint_faces (G : Graph X (Set X)) : (faces G).PairwiseDisjoint id := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
  refine Set.disjoint_left.2 fun z hx hy => hne ?_
  exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm

/-- A face is a set of points off the graph that cannot be enlarged to a connected one. -/
theorem subset_of_mem_faces {F s : Set X} (hF : F ∈ faces G) (hs : IsPreconnected s)
    (hsG : s ⊆ (carrier G)ᶜ) (h : (s ∩ F).Nonempty) : s ⊆ F := by
  obtain ⟨x, hx, rfl⟩ := hF
  obtain ⟨z, hzs, hz⟩ := h
  rw [connectedComponentIn_eq hz]
  exact hs.subset_connectedComponentIn hzs hsG

/-- The rim of a closed 2-cell lies on the graph. -/
theorem rim_subset {φ : closedBall (0 : ℂ) 1 → X} (hφ : Topology.IsEmbedding φ)
    (hF : φ '' {z | (z : ℂ) ∈ ball 0 1} ∈ faces G) :
    φ '' {z | (z : ℂ) ∈ sphere 0 1} ⊆ carrier G := by
  rintro _ ⟨z, hz, rfl⟩
  by_contra hzG
  have hball : Subtype.val '' {w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ ball 0 1} = ball 0 1 := by
    ext w
    exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ hv, fun hw => ⟨⟨w, ball_subset_closedBall hw⟩, hw, rfl⟩⟩
  have hcl : φ z ∈ closure (φ '' {w | (w : ℂ) ∈ ball 0 1}) := by
    refine image_closure_subset_closure_image hφ.continuous ⟨z, ?_, rfl⟩
    rw [closure_subtype, hball, closure_ball _ one_ne_zero]
    exact z.2
  have hconn : IsPreconnected (φ '' {w | (w : ℂ) ∈ ball 0 1}) := by
    obtain ⟨x, -, hx⟩ := hF
    exact hx ▸ isPreconnected_connectedComponentIn
  have hsub : φ '' {w | (w : ℂ) ∈ ball 0 1} ⊆ (carrier G)ᶜ := by
    rw [← sUnion_faces]
    exact subset_sUnion_of_mem hF
  have h0 : φ ⟨0, by simp⟩ ∈ φ '' {w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ ball 0 1} :=
    ⟨_, by simp, rfl⟩
  have := subset_of_mem_faces hF
    (hconn.subset_closure (subset_insert (φ z) _) (insert_subset hcl subset_closure))
    (insert_subset hzG hsub) ⟨_, mem_insert_of_mem _ h0, h0⟩ (mem_insert _ _)
  obtain ⟨w, hw, hwz⟩ := this
  rw [hφ.injective hwz] at hw
  simp only [mem_ofPred_eq, mem_ball, mem_sphere] at hw hz
  exact hw.ne hz

/-- A closed 2-cell is an open disc. -/
theorem nonempty_homeomorph {F : Set X} (h : IsClosedTwoCell G F) :
    Nonempty (F ≃ₜ ball (0 : ℂ) 1) := by
  obtain ⟨-, φ, hφ, rfl⟩ := h
  have hemb : Topology.IsEmbedding fun z : ball (0 : ℂ) 1 => φ ⟨z, ball_subset_closedBall z.2⟩ :=
    hφ.comp (Topology.IsEmbedding.inclusion ball_subset_closedBall)
  have hr : (range fun z : ball (0 : ℂ) 1 => φ ⟨z, ball_subset_closedBall z.2⟩) =
      φ '' {z | (z : ℂ) ∈ ball 0 1} := by
    ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨⟨z, ball_subset_closedBall z.2⟩, z.2, hz⟩,
      fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩⟩
  exact ⟨(Homeomorph.setCongr hr.symm).trans hemb.toHomeomorph.symm⟩

/-- An embedded graph all of whose faces are closed 2-cells is 2-cell embedded. -/
theorem isTwoCell_of_isClosedTwoCell (h : IsEmbedded G)
    (hF : ∀ F ∈ faces G, IsClosedTwoCell G F) : IsTwoCell G :=
  ⟨h, fun F hF' => nonempty_homeomorph (hF F hF')⟩

end General

/-! ### The equator of the sphere -/

/-- The round sphere. -/
abbrev Sphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem coord_sq (x : Sphere) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h : ‖x.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
  rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, sq_abs] at h

/-- The point of the sphere with the given coordinates. -/
def point (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : Sphere :=
  ⟨!₂[a, b, c], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simpa using h⟩

theorem ext_coord {x y : Sphere} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) :
    x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- The half of the equator on which the second coordinate has the sign of `s`. -/
def half (s : ℝ) : Set Sphere := {x | x.1 2 = 0 ∧ 0 ≤ s * x.1 1}

/-- The equator as a graph with two vertices and two edges. -/
def equator : Graph Sphere (Set Sphere) :=
  Graph.banana (point 1 0 0 (by norm_num)) (point (-1) 0 0 (by norm_num)) {half 1, half (-1)}

theorem mem_equator_ends {x : Sphere} (h1 : x.1 1 = 0) (h2 : x.1 2 = 0) :
    x = point 1 0 0 (by norm_num) ∨ x = point (-1) 0 0 (by norm_num) := by
  have h := coord_sq x
  rw [h1, h2] at h
  have h0 : (x.1 0 - 1) * (x.1 0 + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact Or.inl (ext_coord (by simpa [point] using sub_eq_zero.1 h0) (by simpa [point] using h1)
      (by simpa [point] using h2))
  · exact Or.inr (ext_coord (by simpa [point] using eq_neg_of_add_eq_zero_left h0)
      (by simpa [point] using h1) (by simpa [point] using h2))

/-- The path along a half of the equator. -/
theorem exists_path_half (s : ℝ) (hs : s ^ 2 = 1) :
    ∃ γ : Path (point 1 0 0 (by norm_num)) (point (-1) 0 0 (by norm_num)),
      range γ = half s ∧ Function.Injective γ := by
  have hr (t : I) : 0 ≤ 1 - (1 - 2 * (t : ℝ)) ^ 2 := by
    nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)]
  have hp (t : I) : (1 - 2 * (t : ℝ)) ^ 2 + (s * √(1 - (1 - 2 * (t : ℝ)) ^ 2)) ^ 2 + 0 ^ 2 = 1 := by
    rw [mul_pow, hs, Real.sq_sqrt (hr t)]
    ring
  refine ⟨⟨⟨fun t => point _ _ _ (hp t), ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (by fun_prop : Continuous fun t : I => 1 - 2 * (t : ℝ))
    · exact (by fun_prop : Continuous fun t : I => s * √(1 - (1 - 2 * (t : ℝ)) ^ 2))
    · exact continuous_const
  · exact ext_coord (by simp [point]) (by simp [point]) (by simp [point])
  · exact ext_coord (by simp [point]; norm_num) (by simp [point]; norm_num) (by simp [point])
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨rfl, ?_⟩
      change 0 ≤ s * (s * √(1 - (1 - 2 * (t : ℝ)) ^ 2))
      rw [← mul_assoc, ← pow_two, hs, one_mul]
      exact Real.sqrt_nonneg _
    · rintro ⟨h2, h1⟩
      have h := coord_sq x
      rw [h2] at h
      have hx : x.1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x.1 1)]
      have hx' := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hx)
      refine ⟨⟨(1 - x.1 0) / 2, by linarith [hx'.2], by linarith [hx'.1]⟩, ?_⟩
      refine ext_coord ?_ ?_ h2.symm
      · change 1 - 2 * ((1 - x.1 0) / 2) = x.1 0
        ring
      · change s * √(1 - (1 - 2 * ((1 - x.1 0) / 2)) ^ 2) = x.1 1
        have : 1 - (1 - 2 * ((1 - x.1 0) / 2)) ^ 2 = (s * x.1 1) ^ 2 := by
          rw [mul_pow, hs]
          linarith
        rw [this, Real.sqrt_sq h1, ← mul_assoc, ← pow_two, hs, one_mul]
  · intro t t' h
    have h0 : (1 - 2 * (t : ℝ)) = 1 - 2 * (t' : ℝ) := congrArg (fun x : Sphere => x.1 0) h
    exact Subtype.ext (by linarith)

/-- The equator is an embedded graph. -/
theorem isEmbedded_equator : IsEmbedded equator := by
  refine ⟨Set.toFinite {_, _}, Set.toFinite {_, _}, ?_, ?_, ?_⟩
  · rintro e x y ⟨he, hxy⟩
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ e = half s := by
      rcases he with rfl | rfl
      exacts [⟨1, by norm_num, rfl⟩, ⟨-1, by norm_num, rfl⟩]
    obtain ⟨γ, hγ, hinj⟩ := exists_path_half s hs
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨γ, hγ, hinj.injOn, hinj.injOn⟩
    · have : Function.Injective γ.symm := hinj.comp unitInterval.symm_bijective.injective
      exact ⟨γ.symm, by rw [Path.symm_range, hγ], this.injOn, this.injOn⟩
  · rintro e x y z ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ hz -
    exacts [hz, hz.symm]
  · intro e f he hf hne x hx
    have hx2 : x.1 2 = 0 := by
      rcases he with rfl | rfl
      exacts [hx.1.1, hx.1.1]
    have hx1 : x.1 1 = 0 := by
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact absurd rfl hne
      · linarith [hx.1.2, hx.2.2]
      · linarith [hx.1.2, hx.2.2]
      · exact absurd rfl hne
    exact mem_equator_ends hx1 hx2

/-- The points on this graph are those of height zero. -/
theorem carrier_equator : carrier equator = {x | x.1 2 = 0} := by
  ext x
  constructor
  · rintro ((rfl | rfl) | ⟨e, rfl | rfl, hx⟩)
    exacts [rfl, rfl, hx.1, hx.1]
  · intro hx
    rcases le_total 0 (x.1 1) with h | h
    · exact Or.inr ⟨_, Or.inl rfl, hx, by simpa using h⟩
    · exact Or.inr ⟨_, Or.inr rfl, hx, by simpa using h⟩

/-- The open hemisphere on the side of the sign of `s`. -/
def hemisphere (s : ℝ) : Set Sphere := {x | 0 < s * x.1 2}

/-- The parametrisation of a closed hemisphere by the unit disc. -/
def cap (s : ℝ) (hs : s ^ 2 = 1) (z : closedBall (0 : ℂ) 1) : Sphere :=
  point (z : ℂ).re (z : ℂ).im (s * √(1 - ‖(z : ℂ)‖ ^ 2)) (by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [mul_pow, hs, Real.sq_sqrt (by nlinarith [norm_nonneg (z : ℂ)]), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring)

theorem isEmbedding_cap (s : ℝ) (hs : s ^ 2 = 1) : Topology.IsEmbedding (cap s hs) := by
  have hcont : Continuous (cap s hs) := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact (by fun_prop : Continuous fun z : closedBall (0 : ℂ) 1 => s * √(1 - ‖(z : ℂ)‖ ^ 2))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine (hcont.isClosedEmbedding fun z w h => ?_).isEmbedding
  exact Subtype.ext (Complex.ext (congrArg (fun x : Sphere => x.1 0) h)
    (congrArg (fun x : Sphere => x.1 1) h))

theorem cap_image_ball (s : ℝ) (hs : s ^ 2 = 1) :
    cap s hs '' {z | (z : ℂ) ∈ ball 0 1} = hemisphere s := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    change 0 < s * (s * √(1 - ‖(z : ℂ)‖ ^ 2))
    have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 hz
    rw [← mul_assoc, ← pow_two, hs, one_mul]
    exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg (z : ℂ)])
  · intro hx
    have h := coord_sq x
    have hz : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      ring
    have hx2 : 0 < x.1 2 ^ 2 := by
      have : (s * x.1 2) ^ 2 = x.1 2 ^ 2 := by rw [mul_pow, hs, one_mul]
      exact this ▸ pow_pos hx 2
    have hlt : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ < 1 := by
      refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
      rw [hz]
      linarith
    refine ⟨⟨⟨x.1 0, x.1 1⟩, mem_closedBall_zero_iff.2 hlt.le⟩, mem_ball_zero_iff.2 hlt,
      ext_coord rfl rfl ?_⟩
    change s * √(1 - ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2) = x.1 2
    have : 1 - ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 = (s * x.1 2) ^ 2 := by
      rw [hz, mul_pow, hs]
      linarith
    rw [this, Real.sqrt_sq (le_of_lt hx), ← mul_assoc, ← pow_two, hs, one_mul]

theorem isPreconnected_hemisphere (s : ℝ) (hs : s ^ 2 = 1) : IsPreconnected (hemisphere s) := by
  rw [← cap_image_ball s hs]
  refine IsPreconnected.image ?_ _ (isEmbedding_cap s hs).continuous.continuousOn
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have : Subtype.val '' {w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ ball 0 1} = ball 0 1 := by
    ext w
    exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ hv, fun hw => ⟨⟨w, ball_subset_closedBall hw⟩, hw, rfl⟩⟩
  rw [this]
  exact (convex_ball 0 1).isPreconnected

theorem isOpen_hemisphere (s : ℝ) : IsOpen (hemisphere s) :=
  isOpen_lt continuous_const (by fun_prop)

/-- The component of the complement of the equator at a point is the hemisphere of the point. -/
theorem connectedComponentIn_equator (s : ℝ) (hs : s = 1 ∨ s = -1) {x : Sphere}
    (hx : x ∈ hemisphere s) : connectedComponentIn (carrier equator)ᶜ x = hemisphere s := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsub : hemisphere s ⊆ (carrier equator)ᶜ := by
    intro y hy
    rw [carrier_equator]
    exact fun h : y.1 2 = 0 => absurd hy (by simp [hemisphere, h])
  refine Subset.antisymm ?_ ((isPreconnected_hemisphere s hs2).subset_connectedComponentIn hx hsub)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_hemisphere s)
    (isOpen_hemisphere (-s)) ?_ ?_ ⟨x, mem_connectedComponentIn (hsub hx), hx⟩
  · refine Set.disjoint_left.2 fun y (hy : 0 < s * y.1 2) (hy' : 0 < -s * y.1 2) => ?_
    linarith
  · intro y hy
    have hy2 : y.1 2 ≠ 0 := by
      have := connectedComponentIn_subset _ _ hy
      rwa [carrier_equator] at this
    have : s * y.1 2 ≠ 0 := mul_ne_zero (by rintro rfl; norm_num at hs) hy2
    rcases this.lt_or_gt with h | h
    · exact Or.inr (by simpa [hemisphere] using h)
    · exact Or.inl h

/-- The equator has two faces, the open hemispheres. -/
theorem faces_equator : faces equator = {hemisphere 1, hemisphere (-1)} := by
  ext F
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [carrier_equator] at hx
    rcases (show x.1 2 ≠ 0 from hx).lt_or_gt with h | h
    · exact Or.inr (connectedComponentIn_equator (-1) (Or.inr rfl) (by simpa [hemisphere] using h))
    · exact Or.inl (connectedComponentIn_equator 1 (Or.inl rfl) (by simpa [hemisphere] using h))
  · have h (s : ℝ) (hs : s = 1 ∨ s = -1) : hemisphere s ∈ faces equator := by
      have hp : point 0 0 s (by rcases hs with rfl | rfl <;> norm_num) ∈ hemisphere s := by
        rcases hs with rfl | rfl <;> simp [hemisphere, point]
      have hc := connectedComponentIn_equator s hs hp
      exact ⟨_, connectedComponentIn_nonempty_iff.1 ⟨_, hc ▸ hp⟩, hc⟩
    rintro (rfl | rfl)
    exacts [h 1 (Or.inl rfl), h (-1) (Or.inr rfl)]

/-- These are two different faces. -/
theorem ncard_faces_equator : (faces equator).ncard = 2 := by
  rw [faces_equator, ncard_pair]
  intro h
  have : point 0 0 1 (by norm_num) ∈ hemisphere 1 := by simp [hemisphere, point]
  rw [h] at this
  simp [hemisphere, point] at this
  linarith

/-- Both faces of the equator are closed 2-cells. -/
theorem isClosedTwoCell_equator {F : Set Sphere} (hF : F ∈ faces equator) :
    IsClosedTwoCell equator F := by
  refine ⟨hF, ?_⟩
  rw [faces_equator] at hF
  rcases hF with rfl | rfl
  · exact ⟨_, isEmbedding_cap 1 (by norm_num), cap_image_ball 1 _⟩
  · exact ⟨_, isEmbedding_cap (-1) (by norm_num), cap_image_ball (-1) _⟩

/-- The equator is 2-cell embedded in the sphere. -/
theorem isTwoCell_equator : IsTwoCell equator :=
  isTwoCell_of_isClosedTwoCell isEmbedded_equator fun _ => isClosedTwoCell_equator

/-! ### A single vertex on the sphere, and no vertex -/

theorem isEmbedded_noEdge {X : Type*} [TopologicalSpace X] {V : Set X} (hV : V.Finite) :
    IsEmbedded (Graph.noEdge V (Set X)) :=
  ⟨hV, finite_empty, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim, fun _ _ h => h.elim⟩

/-- Isolated vertices are points of a graph. -/
theorem carrier_noEdge {X : Type*} (V : Set X) :
    carrier (Graph.noEdge V (Set X)) = V := by
  simp [carrier]

/-- A single vertex is 2-cell embedded in the sphere. -/
theorem isTwoCell_vertex (v : Sphere) : IsTwoCell (Graph.noEdge {v} (Set Sphere)) := by
  refine ⟨isEmbedded_noEdge (finite_singleton v), ?_⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let e : ({v}ᶜ : Set Sphere) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      ((stereographic' 2 v).toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  let e' : ({v}ᶜ : Set Sphere) ≃ₜ ball (0 : ℂ) 1 :=
    e.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.trans Homeomorph.unitBall)
  have hc : IsPreconnected ({v}ᶜ : Set Sphere) := by
    have : ({v}ᶜ : Set Sphere) = range fun z => ((e.symm z : ({v}ᶜ : Set Sphere)) : Sphere) := by
      rw [range_comp' Subtype.val e.symm, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
    rw [this]
    exact isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
  rintro _ ⟨x, hx, rfl⟩
  rw [carrier_noEdge] at hx ⊢
  rw [hc.connectedComponentIn hx]
  exact ⟨e'⟩

/-- The face around a single vertex of the sphere is not a closed 2-cell, as the whole rim would
have to go to the vertex. -/
theorem not_isClosedTwoCell_vertex (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ IsClosedTwoCell (Graph.noEdge {v} _) F := by
  rintro ⟨hF, φ, hφ, rfl⟩
  have h := rim_subset hφ hF
  rw [carrier_noEdge] at h
  have h1 : φ ⟨1, by simp⟩ = v := h ⟨_, by simp, rfl⟩
  have h2 : φ ⟨-1, by simp⟩ = v := h ⟨_, by simp, rfl⟩
  have := congrArg Subtype.val (hφ.injective (h1.trans h2.symm))
  norm_num at this

/-- The graph without vertices is not 2-cell embedded in the sphere. -/
theorem not_isTwoCell_empty :
    ¬ IsTwoCell (Graph.noEdge ∅ (Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  rintro ⟨-, h⟩
  have hc : (carrier (Graph.noEdge ∅ (Set Sphere)))ᶜ = univ := by rw [carrier_noEdge, compl_empty]
  obtain ⟨e⟩ := h _ ⟨point 1 0 0 (by norm_num), hc ▸ mem_univ _, rfl⟩
  rw [hc, connectedComponentIn_univ] at e
  have : CompactSpace (ball (0 : ℂ) 1) := by
    have := isCompact_iff_compactSpace.1
      (isClosed_connectedComponent (x := point 1 0 0 (by norm_num))).isCompact
    exact e.compactSpace
  have hcl : closure (ball (0 : ℂ) 1) = ball 0 1 :=
    (isCompact_iff_compactSpace.2 this).isClosed.closure_eq
  rw [closure_ball _ one_ne_zero] at hcl
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) 1 := hcl ▸ (by simp : (1 : ℂ) ∈ closedBall (0 : ℂ) 1)
  simp at h1

/-! ### Graphs that are not embedded -/

/-- Two edges in the plane that cross away from the vertices do not form an embedded graph. -/
theorem not_isEmbedded_crossing :
    ¬ IsEmbedded (Graph.banana (0 : ℂ) 1 {{z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = 0},
      {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re) * (1 - 2 * z.re)}}) := by
  intro h
  have hne : {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = 0} ≠
      {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re) * (1 - 2 * z.re)} := by
    intro h
    have : (⟨1 / 4, 0⟩ : ℂ) ∈ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = 0} := by norm_num
    rw [h] at this
    have := this.2.2
    norm_num at this
  rcases h.inter_subset (Or.inl rfl) (Or.inr rfl) hne
    (show (⟨1 / 2, 0⟩ : ℂ) ∈ _ by constructor <;> norm_num) with h | h
  all_goals
    have := congrArg Complex.re h
    norm_num at this

/-- A graph with infinitely many vertices does not count as embedded. -/
theorem not_isEmbedded_univ : ¬ IsEmbedded (Graph.noEdge (univ : Set ℂ) (Set ℂ)) :=
  fun h => infinite_univ h.finite_vertexSet

/-- Nor does one with infinitely many edges. -/
theorem not_isEmbedded_parabolas :
    ¬ IsEmbedded (Graph.banana (0 : ℂ) 1
      (range fun c : ℝ => {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = c * (z.re * (1 - z.re))})) := by
  refine fun h => infinite_range_of_injective (fun c c' hc => ?_) h.finite_edgeSet
  have : (⟨1 / 2, c * (1 / 2 * (1 - 1 / 2))⟩ : ℂ) ∈
      {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = c * (z.re * (1 - z.re))} := by norm_num
  rw [show {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = c * (z.re * (1 - z.re))} = _ from hc] at this
  have := this.2.2
  norm_num at this
  exact this

/-! ### Graphs in the sphere given by darts -/

section Darts

open Surface (EmbeddedSphereGraph)

variable {V D : Type*} (G : EmbeddedSphereGraph V D)

theorem chart_ne_arc (v : V) (d : D) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : G.chart v 0 ≠ G.arc d t := by
  intro h
  obtain ⟨e, -, r, hr, h0⟩ := G.mem_radius v 0 (by simp) d t ht h
  exact mul_ne_zero (by exact_mod_cast hr.1.ne') (Circle.coe_ne_zero (G.direction e)) h0.symm

theorem arc_one (d : D) : G.arc d 1 = G.chart (G.base (G.flip d)) 0 := by
  rw [← G.arc_zero, G.arc_flip d 0 (by simp), sub_zero]

theorem arc_flip_image (d : D) : G.arc (G.flip d) '' Icc 0 1 = G.arc d '' Icc 0 1 := by
  have h (d : D) : G.arc (G.flip d) '' Icc 0 1 ⊆ G.arc d '' Icc 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨1 - t, Icc.mem_iff_one_sub_mem.1 ht, (G.arc_flip d t ht).symm⟩
  exact (h d).antisymm (by simpa only [G.flip_flip] using h (G.flip d))

theorem eq_or_eq_flip {d e : D} (h : G.arc d '' Icc 0 1 = G.arc e '' Icc 0 1) :
    e = d ∨ e = G.flip d := by
  have hd : G.arc d (1 / 2) ∈ G.arc e '' Icc 0 1 := h ▸ mem_image_of_mem _ (by norm_num)
  obtain ⟨t, ht, hte⟩ := hd
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h0 : t ≠ 0 := by
    rintro rfl
    exact chart_ne_arc G _ d hm (by rw [← hte, G.arc_zero])
  have h1 : t ≠ 1 := by
    rintro rfl
    exact chart_ne_arc G _ d hm (by rw [← hte, arc_one])
  rcases G.eq_of_arc_eq hm ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩ hte.symm with h | h
  exacts [Or.inl h.1, Or.inr h.1]

/-- The graph in the sphere whose edges are the closed arcs of the darts. -/
def ofDarts : Graph Sphere (Set Sphere) where
  vertexSet := range fun v => G.chart v 0
  IsLink e x y := ∃ d, e = G.arc d '' Icc 0 1 ∧ x = G.arc d 0 ∧ y = G.arc d 1
  isLink_symm _ _ := ⟨by
    rintro _ _ ⟨d, rfl, rfl, rfl⟩
    exact ⟨G.flip d, (arc_flip_image G d).symm, by rw [arc_one, G.arc_zero],
      by rw [arc_one, G.flip_flip, G.arc_zero]⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ ⟨d, rfl, rfl, rfl⟩ ⟨e, he, rfl, rfl⟩
    rcases eq_or_eq_flip G he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [arc_one, G.flip_flip, G.arc_zero])
  left_mem_of_isLink := by
    rintro _ _ _ ⟨d, -, rfl, -⟩
    exact ⟨_, (G.arc_zero d).symm⟩

theorem mem_Ioo_or {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (0 : ℝ) 1 ∨ t = 0 ∨ t = 1 := by
  rcases ht.1.eq_or_lt with h | h
  · exact Or.inr (Or.inl h.symm)
  rcases ht.2.eq_or_lt with h' | h'
  exacts [Or.inr (Or.inr h'), Or.inl ⟨h, h'⟩]

theorem arc_mem_vertexSet (d : D) {t : ℝ} (ht : t = 0 ∨ t = 1) : G.arc d t ∈ V(ofDarts G) := by
  rcases ht with rfl | rfl
  exacts [⟨_, (G.arc_zero d).symm⟩, ⟨_, (arc_one G d).symm⟩]

theorem eq_of_arc_eq_arc (d : D) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : G.arc d s = G.arc d t) : s = t := by
  rcases mem_Ioo_or ht with ht | ht
  · rcases G.eq_of_arc_eq hs ht h with h | h
    exacts [h.2.symm, absurd h.1.symm (G.flip_ne d)]
  · obtain ⟨v, hv⟩ := arc_mem_vertexSet G d ht
    exact absurd (hv.trans h.symm) (chart_ne_arc G v d hs)

/-- A finite graph in the sphere given by darts is an embedded graph. -/
theorem isEmbedded_ofDarts [Finite V] [Finite D] : IsEmbedded (ofDarts G) := by
  refine ⟨finite_range _, ?_, ?_, ?_, ?_⟩
  · refine (finite_range fun d => G.arc d '' Icc 0 1).subset ?_
    rintro _ ⟨_, _, d, rfl, -⟩
    exact ⟨d, rfl⟩
  · rintro _ _ _ ⟨d, rfl, rfl, rfl⟩
    refine ⟨⟨⟨fun t => G.arc d t, (G.continuousOn_arc d).domRestrict⟩, rfl, rfl⟩, ?_, ?_, ?_⟩
    · ext x
      exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, ht⟩, fun ⟨t, ht, hx⟩ => ⟨⟨t, ht⟩, hx⟩⟩
    · intro s hs t ht h
      rcases mem_Ioo_or s.2 with h' | h' | h'
      · exact Subtype.ext (eq_of_arc_eq_arc G d h' t.2 h)
      · rcases mem_Ioo_or t.2 with h'' | h'' | h''
        · exact Subtype.ext (eq_of_arc_eq_arc G d h'' s.2 h.symm).symm
        · exact Subtype.ext (h'.trans h''.symm)
        · exact absurd (Subtype.ext h'') ht.2.ne
      · exact absurd (Subtype.ext h') hs.2.ne
    · intro s hs t ht h
      rcases mem_Ioo_or s.2 with h' | h' | h'
      · exact Subtype.ext (eq_of_arc_eq_arc G d h' t.2 h)
      · exact absurd (Subtype.ext h') hs.1.ne'
      · rcases mem_Ioo_or t.2 with h'' | h'' | h''
        · exact Subtype.ext (eq_of_arc_eq_arc G d h'' s.2 h.symm).symm
        · exact absurd (Subtype.ext h'') ht.1.ne'
        · exact Subtype.ext (h'.trans h''.symm)
  · rintro _ _ _ _ ⟨d, rfl, rfl, rfl⟩ ⟨v, rfl⟩ ⟨t, ht, hv⟩
    rcases mem_Ioo_or ht with ht | rfl | rfl
    exacts [absurd hv.symm (chart_ne_arc G v d ht), Or.inl hv.symm, Or.inr hv.symm]
  · rintro _ _ ⟨_, _, d, rfl, -⟩ ⟨_, _, e, rfl, -⟩ hne _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
    rcases mem_Ioo_or hs with hs | hs
    · rcases mem_Ioo_or ht with ht | ht
      · rcases G.eq_of_arc_eq hs ht hst.symm with h | h
        · exact absurd (h.1 ▸ rfl) hne
        · exact absurd (by rw [h.1, arc_flip_image]) hne
      · exact hst ▸ arc_mem_vertexSet G e ht
    · exact arc_mem_vertexSet G d hs

/-- It has the same faces. -/
theorem faces_ofDarts : faces (ofDarts G) = G.faces := by
  have : carrier (ofDarts G) = G.carrier := by
    ext x
    constructor
    · rintro (hx | ⟨_, ⟨_, _, d, rfl, -⟩, t, ht, rfl⟩)
      · exact Or.inl hx
      · rcases mem_Ioo_or ht with ht | ht
        exacts [Or.inr (mem_iUnion.2 ⟨d, t, ht, rfl⟩), Or.inl (arc_mem_vertexSet G d ht)]
    · rintro (hx | hx)
      · exact Or.inl hx
      · obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact Or.inr ⟨_, ⟨_, _, d, rfl, rfl, rfl⟩, t, Ioo_subset_Icc_self ht, rfl⟩
  rw [faces, this]
  rfl

end Darts

end

end Published2.EmbeddedGraphTests
