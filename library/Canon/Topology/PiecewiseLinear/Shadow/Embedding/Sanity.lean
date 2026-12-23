import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Lemmas.Topology.PiecewiseLinear.FlatSkeleton
import Canon.Lemmas.Topology.PiecewiseLinear.OctahedronShadow
import Canon.Topology.PiecewiseLinear.LocallyFlat
import Canon.Topology.PiecewiseLinear.Shadow.Embedding

/-!
# Tests for flat simple subpolyhedra and regions

The octahedron in a hyperplane of four-space is flat in a box around it, also when four-space is a
hyperplane of five-space, and is its only region.  It is not flat in itself, in a box whose boundary
it touches, or in a box with a whisker at one of its points.  The triple line has singular points;
two far squares are two regions.

The 2-skeleton of the 4-simplex, in four-space, is flat in a box around it with charts at
its vertices, edges and triangles; its regions are open triangles, although it is connected.  In
every simple polyhedron without boundary the singular set consists of the triple and vertex
points, and the regions are open, connected and partition the rest.
-/

namespace ShadowEmbeddingSanity

open Set Topology Geometry.SimplicialComplex SpineModel OctahedronShadow SimplePolyhedronSanity

/-- An affine copy of the octahedron is flat in the copy of the box around it. -/
private theorem isFlat_image {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : (Fin 4 → ℝ) →ᵃ[ℝ] F} (hA : Function.Injective A)
    (hP : IsCompactPolyhedron (A '' sphere)) :
    IsFlatSimpleSubpolyhedron (A '' sphere) (A '' box) := by
  refine ⟨isClosedPLSimplePolyhedron_image hA hP, fun _ ⟨x, hx, hAx⟩ => ?_⟩
  obtain ⟨g, hg, h0, hsub, hn, hiff⟩ := exists_chart_image hA hx
  rw [hAx] at h0 hn
  refine ⟨g, disc, by simp, hg, h0, hsub, hn, fun p hp => ?_⟩
  rw [hiff p hp]
  have h1 := abs_le.2 (show -1 ≤ p 0 ∧ p 0 ≤ 1 from ⟨hp.1 0, hp.2 0⟩)
  have h2 := abs_le.2 (show -1 ≤ p 1 ∧ p 1 ≤ 1 from ⟨hp.1 1, hp.2 1⟩)
  simp [disc, h1, h2]

/-- The octahedron is flat in the box around it. -/
theorem isFlat_sphere_box : IsFlatSimpleSubpolyhedron sphere box := by
  simpa using isFlat_image (A := AffineMap.id ℝ (Fin 4 → ℝ)) (fun _ _ h => h)
    (by simpa using isCompactPolyhedron_sphere)

/-- All points of the octahedron have disc neighbourhoods. -/
theorem discPoints_sphere : discPoints sphere = sphere :=
  Subset.antisymm (sep_subset _ _) fun x hx => ⟨hx, by
    have h := kind_image (A := AffineMap.id ℝ (Fin 4 → ℝ)) (fun _ _ h => h) hx
    simpa using h⟩

/-- The octahedron is one region. -/
theorem regionAt_sphere {x : Fin 4 → ℝ} (hx : x ∈ sphere) : regionAt sphere x = sphere := by
  rw [regionAt, discPoints_sphere]
  exact isPreconnected_sphere.connectedComponentIn hx

/-- In a space of dimension four a flat simple subpolyhedron is in the interior. -/
theorem subset_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h4 : Module.finrank ℝ E = 4) {X W : Set E}
    (h : IsFlatSimpleSubpolyhedron X W) : X ⊆ interior W := fun x hx => by
  obtain ⟨g, m, -, hg, h0, hsub, -, -⟩ := h.2 x hx
  exact interior_mono hsub (h0 ▸ mem_interior_image_cube h4 hg)

/-- The octahedron is not flat in itself. -/
theorem not_isFlat_self : ¬IsFlatSimpleSubpolyhedron sphere sphere := fun h => by
  obtain ⟨g, m, -, -, -, hsub, -, hiff⟩ := h.2 ![1, 0, 0, 0] (by simp [sphere])
  have hp : (![0, 0, 0, 1] : Fin 4 → ℝ) ∈ Icc (-1) 1 :=
    ⟨fun l => by fin_cases l <;> simp, fun l => by fin_cases l <;> simp⟩
  simpa using ((hiff _ hp).1 (hsub (mem_image_of_mem g hp))).2

/-- The unit box, whose boundary the octahedron touches. -/
def unitBox : Set (Fin 4 → ℝ) :=
  Icc (-1) 1

/-- The octahedron is not flat in a box whose boundary it touches. -/
theorem not_isFlat_touching : ¬IsFlatSimpleSubpolyhedron sphere unitBox := fun h => by
  have hx := subset_interior (Module.finrank_fin_fun ℝ) h
    (show (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ sphere by simp [sphere])
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hx
  have hy : (![1, 0, 0, 0] + Pi.single 0 (ε / 2) : Fin 4 → ℝ) ∈ unitBox :=
    interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith))
  have := hy.2 0
  simp at this
  linarith

/-- The empty set is not flat in anything. -/
theorem not_isFlat_empty (W : Set (Fin 4 → ℝ)) : ¬IsFlatSimpleSubpolyhedron ∅ W :=
  fun h => h.1.1.ne_empty rfl

/-- Four-space as a hyperplane of five-space. -/
noncomputable def pad : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 5 → ℝ) :=
  (LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2, LinearMap.proj 3,
    (0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)]).toAffineMap

/-- The box in a hyperplane of five-space is a 4-manifold that is nowhere a neighbourhood in that
space; the octahedron is flat in it all the same. -/
theorem isFlat_pad : IsFlatSimpleSubpolyhedron (pad '' sphere) (pad '' box) := by
  have hpad : ∀ x, pad x = ![x 0, x 1, x 2, x 3, 0] := fun x => by
    funext l; fin_cases l <;> simp [pad]
  refine isFlat_image (fun x y h => ?_) ?_
  · rw [hpad, hpad] at h
    funext l
    fin_cases l
    exacts [congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3]
  · convert isCompactPolyhedron_inter (![-1, -1, -1, 0, 0] : Fin 5 → ℝ) ![1, 1, 1, 0, 0]
      ![0, 1, 2] using 1
    ext x
    constructor
    · rintro ⟨y, ⟨h3, hs⟩, rfl⟩
      have h0 := abs_le.1 (show |y 0| ≤ 1 by linarith [abs_nonneg (y 1), abs_nonneg (y 2)])
      have h1 := abs_le.1 (show |y 1| ≤ 1 by linarith [abs_nonneg (y 0), abs_nonneg (y 2)])
      have h2 := abs_le.1 (show |y 2| ≤ 1 by linarith [abs_nonneg (y 0), abs_nonneg (y 1)])
      rw [hpad]
      refine ⟨⟨fun l => ?_, fun l => ?_⟩, by simpa [sub_eq_zero] using hs⟩ <;>
        fin_cases l <;> simp [h0, h1, h2, h3]
    · rintro ⟨⟨h1, h2⟩, h⟩
      refine ⟨![x 0, x 1, x 2, 0], ⟨rfl, by simpa [sub_eq_zero] using h⟩, ?_⟩
      rw [hpad]
      funext l
      fin_cases l
      exacts [rfl, rfl, rfl, le_antisymm (h1 3) (h2 3), le_antisymm (h1 4) (h2 4)]

/-- A whisker at a point of the octahedron, out of the hyperplane. -/
def whisker : Set (Fin 5 → ℝ) :=
  {z | z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 ∧ 0 ≤ z 4 ∧ z 4 ≤ 1}

/-- The octahedron is not flat in the box with a whisker. -/
theorem not_isFlat_whisker :
    ¬IsFlatSimpleSubpolyhedron (pad '' sphere) (pad '' box ∪ whisker) := by
  intro h
  obtain ⟨g, m, -, hg, h0, hsub, hn, -⟩ :=
    h.2 (pad ![1, 0, 0, 0]) ⟨_, by simp [sphere], rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hn
  let t := min (ε / 2) 1
  have ht : 0 < t := lt_min (by linarith) one_pos
  let z : Fin 5 → ℝ := pad ![1, 0, 0, 0] + Pi.single 4 t
  have hz : z ∈ g '' Icc (-1) 1 := hball ⟨by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
      abs_of_pos ht]
    linarith [min_le_left (ε / 2) 1], .inr (by simp [whisker, z, pad, t, ht.le])⟩
  obtain ⟨p, hp, hpz⟩ := hz
  have hp4 : 0 < g p 4 := by rw [hpz]; simp [z, pad, ht]
  -- the preimage of the whisker contains an open set
  have hc : ContinuousOn (fun q => g q 4) (Icc (-1) 1) :=
    (continuous_apply 4).comp_continuousOn hg.continuousOn
  obtain ⟨V, hVo, hV⟩ := continuousOn_iff'.1 hc _ isOpen_Ioi
  have hpV : p ∈ V := (hV.subset ⟨hp4, hp⟩).1
  have hcl : p ∈ closure (interior (Icc (-1 : Fin 4 → ℝ) 1)) := by
    rw [Convex.closure_interior_eq_closure_of_nonempty_interior (𝕜 := ℝ) (convex_Icc _ _)
      ⟨0, zero_mem_interior_cube 4⟩]
    exact subset_closure hp
  obtain ⟨q, hqV, hq⟩ := mem_closure_iff.1 hcl V hVo hpV
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 (hVo.inter isOpen_interior) q ⟨hqV, hq⟩
  have hline : ∀ u ∈ Metric.ball q r, g u = pad ![1, 0, 0, 0] + Pi.single 4 (g u 4) := by
    intro u hu
    have huI : u ∈ Icc (-1) 1 := interior_subset (hrV hu).2
    have hu4 : 0 < g u 4 := (hV.symm.subset ⟨(hrV hu).1, huI⟩).1
    rcases hsub (mem_image_of_mem g huI) with ⟨v, -, hv⟩ | ⟨e0, e1, e2, e3, -⟩
    · rw [← hv] at hu4
      simp [pad] at hu4
    · ext l
      fin_cases l <;> simp [pad, e0, e1, e2, e3]
  let ψ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun u => Pi.single 0 (g u 4)
  have hψ : InjOn ψ (Metric.ball q r) := fun u hu v hv e => hg.1 (interior_subset (hrV hu).2)
    (interior_subset (hrV hv).2) (by
      rw [hline u hu, hline v hv, show g u 4 = g v 4 by simpa [ψ] using congrFun e 0])
  have hψc : ContinuousOn ψ (Metric.ball q r) :=
    (continuous_single (A := fun _ : Fin 4 => ℝ) 0).comp_continuousOn
      (hc.mono fun u hu => interior_subset (hrV hu).2)
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.1 isOpen_interior _
    (Brouwer.mem_interior_image_of_injOn rfl hψc hψ
      (mem_interior_iff_mem_nhds.2 (Metric.ball_mem_nhds q hr)))
  obtain ⟨u, -, hu⟩ := interior_subset (hδball (show ψ q + Pi.single 1 (δ / 2) ∈
    Metric.ball (ψ q) δ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith))
  have := congrFun hu 1
  simp [ψ] at this
  linarith

/-- A flat simple subpolyhedron is locally flat in a hyperplane and is a simple polyhedron. -/
theorem isLocallyFlatInHyperplane_and_isPLSimplePolyhedron {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X W : Set E} (h : IsFlatSimpleSubpolyhedron X W) :
    IsLocallyFlatInHyperplane X W ∧ IsPLSimplePolyhedron X :=
  ⟨fun x hx => by
    obtain ⟨g, m, -, hg, h0, hsub, hn, hiff⟩ := h.2 x hx
    exact ⟨g, hg, h0, hsub, hn, fun p hp hpX => ((hiff p hp).1 hpX).2⟩,
  h.1.1, h.1.2.1, fun x hx => (h.1.2.2 x hx).imp id fun h => h.imp id .inl⟩

/-! ### Regions -/

/-- The centre of the triple line has no disc neighbourhood. -/
theorem zero_notMem_discPoints_tripleLine : (0 : Fin 3 → ℝ) ∉ discPoints tripleLine := by
  rintro ⟨h3, hk⟩
  have hk' := isSpinePointOfKind_of_isPLPointOfKind (by simp [disc]) h3 hk
  obtain ⟨N, hN, -, e, he, -⟩ := hk'
  refine not_isPlanarAt_tripleLine h3 ((SpineWitness.isPlanarAt_iff e (y := ⟨_, he⟩) hN).2 ?_)
  exact isPlanarAt_disc _

/-- A point outside the disc points has empty region. -/
theorem regionAt_tripleLine_zero : regionAt tripleLine (0 : Fin 3 → ℝ) = ∅ :=
  connectedComponentIn_eq_empty zero_notMem_discPoints_tripleLine

/-- Two far squares. -/
def twoSquares : Set (Fin 3 → ℝ) :=
  disc ∪ {z | z 2 = 2 ∧ |z 0| ≤ 1 ∧ |z 1| ≤ 1}

/-- The centres of the squares have disc neighbourhoods. -/
theorem centres_mem_discPoints :
    (0 : Fin 3 → ℝ) ∈ discPoints twoSquares ∧ ![0, 0, 2] ∈ discPoints twoSquares := by
  constructor
  · refine ⟨.inl (by simp [disc]), fun y => y, isPLEmbeddingOn_affine isCompactPolyhedron_disc
      (AffineMap.id ℝ _) (fun _ _ _ _ h => h), rfl, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact .inl hy
    · refine mem_nhdsWithin_box one_pos fun z hz hzx => ⟨z, ?_, rfl⟩
      rcases hz with hz | ⟨h2, -⟩
      · exact hz
      · have := hzx 2; simp [h2] at this
  · let A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
      AffineMap.id ℝ _ + AffineMap.const ℝ _ ![0, 0, 2]
    have hA : ∀ y, A y = y + ![0, 0, 2] := fun y => by simp [A]
    refine ⟨.inr (by simp), A, isPLEmbeddingOn_affine isCompactPolyhedron_disc A ?_,
      by simp [hA], ?_, ?_⟩
    · intro y _ z _ h; rw [hA, hA] at h; exact add_right_cancel h
    · rintro _ ⟨y, ⟨h2, h0, h1⟩, rfl⟩
      exact .inr ⟨by rw [hA, Pi.add_apply, h2]; simp, by rw [hA, Pi.add_apply]; simpa using h0,
        by rw [hA, Pi.add_apply]; simpa using h1⟩
    · refine mem_nhdsWithin_box one_pos fun z hz hzx =>
        ⟨z - ![0, 0, 2], ?_, by rw [hA, sub_add_cancel]⟩
      rcases hz with ⟨h2, -⟩ | ⟨h2, h0, h1⟩
      · have := hzx 2; simp [h2] at this
      · refine ⟨?_, ?_, ?_⟩
        · rw [Pi.sub_apply, h2]; simp
        · rw [Pi.sub_apply]; simpa using h0
        · rw [Pi.sub_apply]; simpa using h1

/-- The two squares are different regions. -/
theorem notMem_regionAt_twoSquares : ![0, 0, 2] ∉ regionAt twoSquares 0 := by
  intro h
  obtain ⟨z, hz, hz1⟩ := (isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn centres_mem_discPoints.1) h (continuous_apply 2).continuousOn)
    (show (1 : ℝ) ∈ Icc _ _ by simp)
  rcases (connectedComponentIn_subset _ _ hz).1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    simp [h2] at hz1

/-- The disc points of the square are its inner points. -/
theorem discPoints_disc : discPoints disc = {x ∈ disc | |x 0| < 1 ∧ |x 1| < 1} := by
  refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩) fun x hx =>
    ⟨hx.1, kind_disc_inner hx.1 hx.2.1 hx.2.2⟩
  have hmem : ∀ z ∈ disc, |z 0| ≤ 1 ∧ |z 1| ≤ 1 := fun z hz => hz.2
  obtain ⟨hxd, f, hf, hf0, hsub, -⟩ := hx
  let φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => ![f ![y 0, y 1, 0] 0, f ![y 0, y 1, 0] 1]
  have hι : ∀ y ∈ Icc (-1 : Fin 2 → ℝ) 1, ![y 0, y 1, 0] ∈ disc := fun y hy =>
    ⟨by simp, by simpa [abs_le] using ⟨(hy.1 0 : -1 ≤ y 0), (hy.2 0 : y 0 ≤ 1)⟩,
      by simpa [abs_le] using ⟨(hy.1 1 : -1 ≤ y 1), (hy.2 1 : y 1 ≤ 1)⟩⟩
  have hc : ContinuousOn (fun y : Fin 2 → ℝ => f ![y 0, y 1, 0]) (Icc (-1) 1) :=
    hf.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hι
  have hφc : ContinuousOn φ (Icc (-1) 1) := continuousOn_pi.2 fun l => by
    fin_cases l
    · simpa [φ, Function.comp_def] using (continuous_apply 0).comp_continuousOn hc
    · simpa [φ, Function.comp_def] using (continuous_apply 1).comp_continuousOn hc
  have hφi : InjOn φ (Icc (-1) 1) := fun a ha b hb e => by
    have e' : f ![a 0, a 1, 0] = f ![b 0, b 1, 0] := by
      funext l
      fin_cases l
      · simpa [φ] using congrFun e 0
      · simpa [φ] using congrFun e 1
      · exact (hsub (mem_image_of_mem f (hι a ha))).1.trans
          (hsub (mem_image_of_mem f (hι b hb))).1.symm
    have := hf.1 (hι a ha) (hι b hb) e'
    funext l
    fin_cases l
    · simpa using congrFun this 0
    · simpa using congrFun this 1
  have h00 : (![(0 : Fin 2 → ℝ) 0, (0 : Fin 2 → ℝ) 1, 0] : Fin 3 → ℝ) = 0 := by
    funext l; fin_cases l <;> simp
  have hint := Brouwer.mem_interior_image_of_injOn rfl hφc hφi (zero_mem_interior_cube 2)
  rw [show φ 0 = ![x 0, x 1] by simp only [φ, h00, hf0]] at hint
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
  have key : ∀ l : Fin 2, |![x 0, x 1] l| < 1 := fun l => by
    have side : ∀ σ : ℝ, |σ| = 1 → |![x 0, x 1] l + σ * (δ / 2)| ≤ 1 := fun σ hσ => by
      obtain ⟨y, hy, e⟩ := interior_subset (hball (show ![x 0, x 1] + Pi.single l (σ * (δ / 2)) ∈
          Metric.ball ![x 0, x 1] δ by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
          abs_mul, hσ, one_mul, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ))
      have hy' := hmem _ (hsub (mem_image_of_mem f (hι y hy)))
      have el := congrFun e l
      simp only [Pi.add_apply, Pi.single_eq_same] at el
      rw [← el]
      fin_cases l
      · simpa [φ] using hy'.1
      · simpa [φ] using hy'.2
    have p := abs_le.1 (side 1 abs_one)
    have n := abs_le.1 (side (-1) (by simp))
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨by simpa using key 0, by simpa using key 1⟩

/-! ### The 2-skeleton of the 4-simplex -/

open SimplexSkeleton

/-- The skeleton in four-space is a simple polyhedron without boundary. -/
theorem isClosedPLSimplePolyhedron_flatSkeleton : IsClosedPLSimplePolyhedron flatSkeleton := by
  refine ⟨⟨project (Pi.single 0 1), mem_image_of_mem _ ⟨fun m => by fin_cases m <;> simp, by simp,
    0, 0, 0, fun m h _ _ => by simp [h]⟩⟩, isCompactPolyhedron_flatSkeleton, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (kind_skeleton hz).imp (kind_flatSkeleton (by simp [disc])) (Or.imp
    (kind_flatSkeleton (mem_tripleLine_iff.2 ⟨by simp, by simp⟩)) (kind_flatSkeleton ?_))
  simp only [vertexCone, mem_iUnion]
  exact ⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert _ _)⟩

/-- The points of the skeleton with three positive weights. -/
def inner : Set (Fin 5 → ℝ) :=
  {z ∈ skeleton | ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < z i ∧ 0 < z j ∧ 0 < z k}

/-- An inner point has no further positive weight. -/
theorem eq_zero_of_three_pos {z : Fin 5 → ℝ} (hz : z ∈ skeleton) {i j k : Fin 5} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hi : 0 < z i) (hj : 0 < z j) (hk : 0 < z k) :
    ∀ m, m ≠ i → m ≠ j → m ≠ k → z m = 0 := by
  obtain ⟨-, -, a, b, c, habc⟩ := hz
  intro m h1 h2 h3
  have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ {a, b, c} := by
    intro l hl
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    have h0 := habc l h.1 h.2.1 h.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> linarith
  have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_le_three.trans
    (by rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]))
  refine habc m (fun h => ?_) (fun h => ?_) fun h => ?_
  all_goals
    have hm : m ∈ ({i, j, k} : Finset (Fin 5)) := heq ▸ by simp [h]
    simp [h1, h2, h3] at hm

/-- The sum of the weights of an inner point. -/
theorem sum_three_pos {z : Fin 5 → ℝ} (hz : z ∈ skeleton) {i j k : Fin 5} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hi : 0 < z i) (hj : 0 < z j) (hk : 0 < z k) :
    z i + z j + z k = 1 := by
  rw [← hz.2.1, ← Finset.sum_subset (s₁ := {i, j, k}) (Finset.subset_univ _) fun l _ hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact eq_zero_of_three_pos hz hij hik hjk hi hj hk l hl.1 hl.2.1 hl.2.2,
    Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
  ring

/-- A point of the skeleton without three positive weights is a vertex or on an edge. -/
theorem vertex_or_edge {z : Fin 5 → ℝ} (hz : z ∈ skeleton) (h : z ∉ inner) :
    (∃ i, z = Pi.single i 1) ∨ ∃ i j, i ≠ j ∧ 0 < z i ∧ 0 < z j ∧ z i + z j = 1 ∧
      ∀ m, m ≠ i → m ≠ j → z m = 0 := by
  obtain ⟨h0, h1, a, b, c, habc⟩ := hz
  obtain ⟨i, j, hrest⟩ : ∃ i j, ∀ m, m ≠ i → m ≠ j → z m = 0 := by
    by_cases hab : a = b
    · exact ⟨a, c, fun m h1 h2 => habc m h1 (hab ▸ h1) h2⟩
    by_cases hac : a = c
    · exact ⟨a, b, fun m h1 h2 => habc m h1 h2 (hac ▸ h1)⟩
    by_cases hbc : b = c
    · exact ⟨a, b, fun m h1 h2 => habc m h1 h2 (hbc ▸ h2)⟩
    rcases (h0 a).eq_or_lt with za | za
    · exact ⟨b, c, fun m h1 h2 =>
        (eq_or_ne m a).elim (fun e => e ▸ za.symm) fun e => habc m e h1 h2⟩
    rcases (h0 b).eq_or_lt with zb | zb
    · exact ⟨a, c, fun m h1 h2 =>
        (eq_or_ne m b).elim (fun e => e ▸ zb.symm) fun e => habc m h1 e h2⟩
    rcases (h0 c).eq_or_lt with zc | zc
    · exact ⟨a, b, fun m h1 h2 =>
        (eq_or_ne m c).elim (fun e => e ▸ zc.symm) fun e => habc m h1 h2 e⟩
    exact absurd ⟨⟨h0, h1, a, b, c, habc⟩, a, b, c, hab, hac, hbc, za, zb, zc⟩ h
  have single : ∀ i, (∀ m, m ≠ i → z m = 0) → z = Pi.single i 1 := fun i hi => by
    rw [Finset.sum_eq_single i (fun m _ hm => hi m hm) (by simp)] at h1
    funext m
    rcases eq_or_ne m i with rfl | hm <;> simp [*]
  by_cases hij : i = j
  · exact .inl ⟨i, single i fun m hm => hrest m hm (hij ▸ hm)⟩
  rcases (h0 i).eq_or_lt with zi | zi
  · exact .inl ⟨j, single j fun m hm =>
      (eq_or_ne m i).elim (fun e => e ▸ zi.symm) fun e => hrest m e hm⟩
  rcases (h0 j).eq_or_lt with zj | zj
  · exact .inl ⟨i, single i fun m hm =>
      (eq_or_ne m j).elim (fun e => e ▸ zj.symm) fun e => hrest m hm e⟩
  refine .inr ⟨i, j, hij, zi, zj, ?_, hrest⟩
  rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _) fun l _ hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact hrest l hl.1 hl.2, Finset.sum_pair hij] at h1
  exact h1

/-- The skeleton is flat in the box, with charts of all three models. -/
theorem isFlat_flatSkeleton : IsFlatSimpleSubpolyhedron flatSkeleton flatBox := by
  refine ⟨isClosedPLSimplePolyhedron_flatSkeleton, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  by_cases h : z ∈ inner
  · obtain ⟨-, i, j, k, hij, hik, hjk, hi, hj, hk⟩ := h
    obtain ⟨g, hg⟩ := exists_chart_triangle hij hik hjk hi hj hk
      (sum_three_pos hz hij hik hjk hi hj hk) (eq_zero_of_three_pos hz hij hik hjk hi hj hk)
    exact ⟨g, disc, by simp, hg⟩
  · rcases vertex_or_edge hz h with ⟨i, rfl⟩ | ⟨i, j, hij, hi, hj, hs, hr⟩
    · obtain ⟨g, hg⟩ := exists_chart_vertex i
      exact ⟨g, vertexCone, by simp, hg⟩
    · obtain ⟨g, hg⟩ := exists_chart_edge hij hi hj hs hr
      exact ⟨g, tripleLine, by simp, hg⟩

/-- The vertices of the skeleton are not disc points. -/
theorem vertex_notMem_discPoints (i : Fin 5) :
    project (Pi.single i 1) ∉ discPoints flatSkeleton := fun h =>
  (not_kind_singular_of_kind_disc h.1 h.2).2 (kind_flatSkeleton
    (by simp only [vertexCone, mem_iUnion]
        exact ⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert _ _)⟩) (kind_vertex i))

/-- The disc points of the skeleton are the points with three positive weights. -/
theorem discPoints_flatSkeleton : discPoints flatSkeleton = project '' inner := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z, hz, rfl⟩, hd⟩
    refine mem_image_of_mem _ (by_contra fun h => ?_)
    rcases vertex_or_edge hz h with ⟨i, rfl⟩ | ⟨i, j, hij, hi, hj, hs, hr⟩
    · exact vertex_notMem_discPoints i ⟨mem_image_of_mem _ hz, hd⟩
    · exact (not_kind_singular_of_kind_disc (mem_image_of_mem _ hz) hd).1
        (kind_flatSkeleton (mem_tripleLine_iff.2 ⟨by simp, by simp⟩) (kind_edge hij hi hj hs hr))
  · rintro _ ⟨z, ⟨hz, i, j, k, hij, hik, hjk, hi, hj, hk⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hz, kind_flatSkeleton (by simp [disc])
      (kind_triangle hij hik hjk hi hj hk (sum_three_pos hz hij hik hjk hi hj hk)
        (eq_zero_of_three_pos hz hij hik hjk hi hj hk))⟩

/-- The open triangle on three labels. -/
def openTriangle (i j k : Fin 5) : Set (Fin 5 → ℝ) :=
  {z ∈ skeleton | 0 < z i ∧ 0 < z j ∧ 0 < z k}

/-- The regions of the skeleton are the open triangles. -/
theorem regionAt_flatSkeleton {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z : Fin 5 → ℝ} (hz : z ∈ openTriangle i j k) :
    regionAt flatSkeleton (project z) = project '' openTriangle i j k := by
  have hsub : project '' openTriangle i j k ⊆ discPoints flatSkeleton := by
    rw [discPoints_flatSkeleton]
    exact image_mono fun w hw => ⟨hw.1, i, j, k, hij, hik, hjk, hw.2⟩
  refine Subset.antisymm (fun y hy => ?_) ?_
  · let u : Set (Fin 4 → ℝ) := {y | 0 < restore y i ∧ 0 < restore y j ∧ 0 < restore y k}
    let v : Set (Fin 4 → ℝ) := {y | ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ 0 < restore y m}
    have hc : ∀ m, Continuous fun y : Fin 4 → ℝ => restore y m := fun m => by
      refine Fin.lastCases ?_ (fun l => ?_) m <;> simp [restore] <;> fun_prop
    have ho : ∀ m, IsOpen {y : Fin 4 → ℝ | 0 < restore y m} := fun m =>
      isOpen_lt continuous_const (hc m)
    have hu : IsOpen u := (ho i).inter ((ho j).inter (ho k))
    have hv : IsOpen v := by
      rw [show v = ⋃ m ∈ {m : Fin 5 | m ≠ i ∧ m ≠ j ∧ m ≠ k}, {y | 0 < restore y m} by
        ext y; simp [v, and_assoc]]
      exact isOpen_biUnion fun m _ => ho m
    have hC : regionAt flatSkeleton (project z) ⊆ project '' inner :=
      discPoints_flatSkeleton ▸ connectedComponentIn_subset _ _
    obtain ⟨w, hw, rfl⟩ := hC hy
    have hres : ∀ w ∈ inner, restore (project w) = w := fun w hw => restore_project hw.1.2.1
    have hcov : regionAt flatSkeleton (project z) ⊆ u ∪ v := fun y' hy' => by
      obtain ⟨w', hw', rfl⟩ := hC hy'
      by_cases h : ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ 0 < w' m
      · exact .inr (by simpa only [v, mem_ofPred_eq, hres w' hw'] using h)
      obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc'⟩ := hw'.2
      have hall : ∀ m, 0 < w' m → m = i ∨ m = j ∨ m = k := fun m hm => by
        by_contra! hne
        exact h ⟨m, hne.1, hne.2.1, hne.2.2, hm⟩
      refine .inl ?_
      simp only [u, mem_ofPred_eq, hres w' hw']
      have a' := hall a ha
      have b' := hall b hb
      have c' := hall c hc'
      rcases a' with rfl | rfl | rfl <;> rcases b' with rfl | rfl | rfl <;>
        rcases c' with rfl | rfl | rfl <;> simp_all
    by_contra hne
    obtain ⟨y', hy', ⟨pi', pj, pk⟩, m, mi, mj, mk, hm⟩ :=
      (isPreconnected_connectedComponentIn (F := discPoints flatSkeleton) (x := project z))
        u v hu hv hcov ⟨project z, mem_connectedComponentIn (hsub (mem_image_of_mem _ hz)),
          by simpa only [u, mem_ofPred_eq, restore_project hz.1.2.1] using hz.2⟩
        ⟨project w, hy, (hcov hy).resolve_left fun h => hne (mem_image_of_mem _
          ⟨hw.1, by simpa only [u, mem_ofPred_eq, hres w hw] using h⟩)⟩
    obtain ⟨w', hw', rfl⟩ := hC hy'
    rw [hres w' hw'] at pi' pj pk hm
    exact hm.ne' (eq_zero_of_three_pos hw'.1 hij hik hjk pi' pj pk m mi mj mk)
  · have heq : openTriangle i j k =
        triangleWeights i j k ∩ {w | 0 < w i ∧ 0 < w j ∧ 0 < w k} := by
      ext w
      exact ⟨fun hw => ⟨⟨hw.1.1, hw.1.2.1,
        eq_zero_of_three_pos hw.1 hij hik hjk hw.2.1 hw.2.2.1 hw.2.2.2⟩, hw.2⟩,
        fun hw => ⟨⟨hw.1.1, hw.1.2.1, i, j, k, hw.1.2.2⟩, hw.2⟩⟩
    refine IsPreconnected.subset_connectedComponentIn ?_ (mem_image_of_mem _ hz) hsub
    refine IsPreconnected.image ?_ _ project.continuous_of_finiteDimensional.continuousOn
    rw [heq]
    refine ((convex_triangleWeights i j k).inter ?_).isPreconnected
    intro x hx y hy s t hs ht hst
    rcases hs.eq_or_lt with h | h
    · obtain rfl : t = 1 := by linarith
      simpa [← h] using hy
    · exact ⟨add_pos_of_pos_of_nonneg (mul_pos h hx.1) (mul_nonneg ht hy.1.le),
        add_pos_of_pos_of_nonneg (mul_pos h hx.2.1) (mul_nonneg ht hy.2.1.le),
        add_pos_of_pos_of_nonneg (mul_pos h hx.2.2) (mul_nonneg ht hy.2.2.le)⟩

/-- The centre of a triangle. -/
noncomputable def centre (i j k : Fin 5) : Fin 5 → ℝ :=
  (1 / 3 : ℝ) • (Pi.single i 1 + Pi.single j 1 + Pi.single k 1)

/-- The centre lies in the open triangle. -/
theorem centre_mem {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    centre i j k ∈ openTriangle i j k := by
  refine ⟨⟨fun m => ?_, ?_, i, j, k, fun m h1 h2 h3 => ?_⟩, ?_, ?_, ?_⟩
  · have h : ∀ l, (0 : ℝ) ≤ (Pi.single l 1 : Fin 5 → ℝ) m := fun l => by
      rcases eq_or_ne m l with rfl | h <;> simp [*]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (h i) (h j)) (h k))
  · simp [centre, ← Finset.mul_sum, Finset.sum_add_distrib]
    norm_num
  · simp [centre, h1, h2, h3]
  · simp [centre, hij, hik]
  · simp [centre, hij.symm, hjk]
  · simp [centre, hik.symm, hjk.symm]

/-- The skeleton is connected, and two of its triangles are different regions. -/
theorem isPreconnected_and_notMem_regionAt_flatSkeleton :
    IsPreconnected flatSkeleton ∧
      project (centre 1 2 3) ∉ regionAt flatSkeleton (project (centre 0 1 2)) := by
  refine ⟨isPreconnected_flatSkeleton, fun h => ?_⟩
  rw [regionAt_flatSkeleton (by decide) (by decide) (by decide)
    (centre_mem (by decide) (by decide) (by decide))] at h
  obtain ⟨w, hw, e⟩ := h
  have hc := centre_mem (show (1 : Fin 5) ≠ 2 by decide) (show (1 : Fin 5) ≠ 3 by decide)
    (show (2 : Fin 5) ≠ 3 by decide)
  have := eq_of_project_eq hw.1.2.1 hc.1.2.1 e
  have h0 := this ▸ hw.2.1
  simp [centre] at h0

/-! ### Singular sets and regions in general -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

/-- The singular set of a simple polyhedron without boundary consists of its triple points and
its vertices. -/
theorem singularSet_eq (h : IsClosedPLSimplePolyhedron X) :
    X \ discPoints X =
      {x ∈ X | IsPLPointOfKind X tripleLine x ∨ IsPLPointOfKind X vertexCone x} :=
  ext fun x => ⟨fun hx => ⟨hx.1, (h.2.2 x hx.1).resolve_left fun hd => hx.2 ⟨hx.1, hd⟩⟩,
    fun hx => ⟨hx.1, fun hd =>
      hx.2.elim (not_kind_singular_of_kind_disc hd.1 hd.2).1
        (not_kind_singular_of_kind_disc hd.1 hd.2).2⟩⟩

/-- The disc points are open in the polyhedron. -/
theorem isOpen_discPoints : IsOpen ((↑) ⁻¹' discPoints X : Set X) :=
  isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨N, hN, -, -, hNX, hk⟩ := exists_nhds_kind_disc hx.2
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact Filter.mem_comap.2 ⟨N, hN, fun y hy => ⟨hNX hy, hk _ hy⟩⟩

/-- Regions are connected and open in the polyhedron. -/
theorem isPreconnected_and_isOpen_regionAt (x : E) :
    IsPreconnected (regionAt X x) ∧ IsOpen ((↑) ⁻¹' regionAt X x : Set X) :=
  ⟨isPreconnected_connectedComponentIn, isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨N, hN, hc, hyN, hNX, hk⟩ := exists_nhds_kind_disc (connectedComponentIn_subset _ _ hy).2
    rw [nhds_subtype_eq_comap_nhdsWithin]
    refine Filter.mem_comap.2 ⟨N, hN, fun z hz => ?_⟩
    show (z : E) ∈ connectedComponentIn (discPoints X) x
    rw [connectedComponentIn_eq hy]
    have hsub : N ⊆ discPoints X := fun w hw => ⟨hNX hw, hk w hw⟩
    exact hc.subset_connectedComponentIn hyN hsub hz⟩

/-- Regions are equal or disjoint, and their union is the set of disc points. -/
theorem regions_partition :
    (∀ x y : E, regionAt X x = regionAt X y ∨ Disjoint (regionAt X x) (regionAt X y)) ∧
      ⋃ x, regionAt X x = discPoints X := by
  refine ⟨fun x y => ?_, Subset.antisymm (iUnion_subset fun x => connectedComponentIn_subset _ _)
    fun x hx => mem_iUnion.2 ⟨x, mem_connectedComponentIn hx⟩⟩
  by_cases h : ∃ z, z ∈ regionAt X x ∧ z ∈ regionAt X y
  · obtain ⟨z, hx, hy⟩ := h
    exact .inl ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  · exact .inr (disjoint_left.2 fun z hx hy => h ⟨z, hx, hy⟩)

/-- A point with a chart of the disc model, in a polyhedron inside the manifold, is a disc
point. -/
theorem mem_discPoints_of_chart {W : Set E} {x : E} {g : (Fin 4 → ℝ) → E}
    (hg : IsPLEmbeddingOn (Icc (-1) 1) g) (h0 : g 0 = x) (hn : g '' Icc (-1) 1 ∈ 𝓝[W] x)
    (hiff : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ X ↔ ![p 0, p 1, p 2] ∈ disc ∧ p 3 = 0)
    (hXW : X ⊆ W) (hx : x ∈ X) : x ∈ discPoints X :=
  ⟨hx, kind_of_chart hg h0 hn hiff hXW isCompactPolyhedron_disc fun q hq => by
    obtain ⟨h2, h0', h1⟩ := hq
    rw [abs_le] at h0' h1
    exact ⟨fun i => by fin_cases i <;> simp [h0', h1, h2],
      fun i => by fin_cases i <;> simp [h0', h1, h2]⟩⟩

end ShadowEmbeddingSanity
