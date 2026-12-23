import Canon.Lemmas.Links2.GraphThickening.LocalHomeomorph
import Canon.Lemmas.Links2.GraphThickening.Region
import Canon.Published2.GraphHandlebody.Sanity

/-!
# Tests for thickened graphs
-/

namespace Published2.GraphThickeningSanity

open Metric Set Topology Manifold ContDiff

/-! ### The regular neighbourhood and the cocores -/

section General

variable {n : ℕ} {V E X : Type*} [TopologicalSpace X] (T : GraphThickening n V E X)

/-- A regular neighbourhood of a finite graph is compact. -/
theorem isCompact_body : IsCompact T.body := by
  have := T.finite_vertices
  have := T.finite_edges
  refine (isCompact_iUnion fun v => isCompact_range ?_).union
    (isCompact_iUnion fun e => isCompact_range ?_)
  · exact T.isEmbedding_ball.continuous.comp continuous_sigmaMk
  · exact T.isEmbedding_tube.continuous.comp continuous_sigmaMk

/-- The core graph lies in the interior of its regular neighbourhood. -/
theorem core_subset_interior_body : T.core ⊆ interior T.body := by
  refine Subset.trans ?_ (interior_maximal ?_ T.isOpen_region)
  · rintro m ((hm | hm) | hm)
    · obtain ⟨v, y, hy, rfl⟩ := mem_iUnion.1 hm
      exact Or.inl (mem_iUnion.2 ⟨v, y, by simp [hy.out], rfl⟩)
    · obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 hm
      exact Or.inr (mem_iUnion.2 ⟨e, p, by simp [hp.out], rfl⟩)
    · obtain ⟨e, b, z, ⟨x, y, hx, hy, hz⟩, rfl⟩ := mem_iUnion₂.1 hm
      obtain ⟨s, hs, hz⟩ := segment_eq_image ℝ (0 : EuclideanSpace ℝ (Fin (n + 1))) y.1 ▸ hz
      rcases hs.2.lt_or_eq with h | rfl
      · refine Or.inl (mem_iUnion.2 ⟨_, z, ?_, rfl⟩)
        have hz' : z.1 = s • y.1 := by simpa using hz.symm
        rw [mem_ofPred_eq, hz', norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_right hs.1 (mem_closedBall_zero_iff.1 y.2)).trans_lt h
      · obtain rfl : y = z := Subtype.ext (by simpa using hz)
        exact Or.inr (mem_iUnion.2 ⟨e, _, by simp [hx], hy⟩)
  · exact union_subset_union (iUnion_mono fun _ => image_subset_range _ _)
      (iUnion_mono fun _ => image_subset_range _ _)

/-- An edge of the core graph joins the vertices at its two ends. -/
theorem joinedIn_core (e : E) : JoinedIn T.core (T.ball (T.ends e false) ⟨0, by simp⟩)
    (T.ball (T.ends e true) ⟨0, by simp⟩) := by
  have hb (v : V) : Continuous (T.ball v) := T.isEmbedding_ball.continuous.comp continuous_sigmaMk
  have ht : Continuous (T.tube e) := T.isEmbedding_tube.continuous.comp continuous_sigmaMk
  let x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨0, by simp⟩
  have h (b : Bool) : JoinedIn T.core (T.ball (T.ends e b) ⟨0, by simp⟩)
      (T.tube e (x, if b then 1 else 0)) := by
    obtain ⟨y, -, hy⟩ := T.tube_end_mem e b x
    have hs (t : unitInterval) : (t : ℝ) • y.1 ∈ segment ℝ 0 y.1 := by
      rw [segment_eq_image]
      exact ⟨t, t.2, by simp⟩
    have hm (t : unitInterval) :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).segment_subset (by simp) y.2 (hs t)
    exact ⟨⟨⟨fun t => T.ball (T.ends e b) ⟨(t : ℝ) • y.1, hm t⟩, by fun_prop⟩, by simp,
      by simp [hy]⟩, fun t => Or.inr (mem_iUnion₂.2 ⟨e, b, _, ⟨x, y, rfl, hy.symm, hs t⟩, rfl⟩)⟩
  refine (h false).trans (.trans ?_ (h true).symm)
  exact ⟨⟨⟨fun t => T.tube e (x, t), by fun_prop⟩, rfl, rfl⟩,
    fun t => Or.inl (Or.inr (mem_iUnion.2 ⟨e, _, rfl, rfl⟩))⟩

/-- A cocore does not meet the 0-handles. -/
theorem disjoint_cocore_ball (e : E) (v : V) : Disjoint (T.cocore e) (range (T.ball v)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨y, hy⟩
  have hp : (p.2 : ℝ) = 1 / 2 := hp
  rcases T.eq_zero_or_eq_one_of_tube_eq_ball e p v y hy.symm with h | h <;> norm_num [h] at hp

/-- A cocore is a disc. -/
theorem nonempty_cocore_homeomorph (e : E) :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ T.cocore e) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h := (T.isEmbedding_tube.comp (.sigmaMk (i := e))).comp (isEmbedding_prodMkLeft half)
  refine ⟨h.toHomeomorph.trans (.setCongr (Set.ext fun m => ⟨?_, ?_⟩))⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, half), rfl, rfl⟩
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    exact ⟨x, congrArg (fun t => T.tube e (x, t)) (Subtype.ext ht.symm)⟩

/-- The core graph crosses a cocore in one point, the centre of the disc. -/
theorem core_inter_cocore (e : E) :
    T.core ∩ T.cocore e = T.tube e '' {p | p.1.1 = 0 ∧ (p.2 : ℝ) = 1 / 2} := by
  have hb {m : X} {v : V} {s} (h : m ∈ T.ball v '' s) : m ∉ T.cocore e := fun h' =>
    (disjoint_cocore_ball T e v).le_bot ⟨h', image_subset_range _ _ h⟩
  refine Subset.antisymm ?_ ?_
  · rintro m ⟨(hm | hm) | hm, hm'⟩
    · obtain ⟨v, hm⟩ := mem_iUnion.1 hm
      exact absurd hm' (hb hm)
    · obtain ⟨f, p, hp, rfl⟩ := mem_iUnion.1 hm
      obtain ⟨q, hq, hqp⟩ := hm'
      obtain ⟨rfl, h⟩ := Sigma.mk.inj
        (T.isEmbedding_tube.injective (a₁ := ⟨e, q⟩) (a₂ := ⟨f, p⟩) hqp)
      exact ⟨q, ⟨eq_of_heq h ▸ hp, hq⟩, hqp⟩
    · obtain ⟨f, b, hm⟩ := mem_iUnion₂.1 hm
      exact absurd hm' (hb hm)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨Or.inl (Or.inr (mem_iUnion.2 ⟨e, p, hp.1, rfl⟩)), p, hp.2, rfl⟩

/-- A space whose connected subsets are points contains no thickened graph with a vertex. -/
theorem isEmpty_of_totallyDisconnectedSpace [TotallyDisconnectedSpace X] [Nonempty V] :
    IsEmpty (GraphThickening n V E X) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  have hc : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have hv : Continuous (T.ball v) := T.isEmbedding_ball.continuous.comp continuous_sigmaMk
  have h := (isPreconnected_range hv).subsingleton
  let y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h0 := T.isEmbedding_ball.injective (a₁ := ⟨v, y⟩)
    (a₂ := ⟨v, ⟨0, mem_closedBall_self zero_le_one⟩⟩) (h (mem_range_self _) (mem_range_self _))
  have h1 := congrArg (fun z => z.2.1 0) h0
  simp [y] at h1

/-- The handles do not reach the boundary of a manifold: no thickened graph fills a closed ball. -/
theorem body_ne_univ
    (T : GraphThickening n V E (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    T.body ≠ univ := by
  have key {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (hF : Module.finrank ℝ F = n + 1)
      (φ : OpenPartialHomeomorph F (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) {p : F}
      (hp : p ∈ φ.source) : ‖(φ p).1‖ < 1 := by
    have h1 := Brouwer.isOpen_image_of_injOn_of_finrank_eq (F := EuclideanSpace ℝ (Fin (n + 1)))
      (by simpa using hF) φ.open_source (continuous_subtype_val.comp_continuousOn φ.continuousOn)
      fun x hx y hy h => φ.injOn hx hy (Subtype.ext h)
    have h2 : (φ p).1 ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      interior_maximal (by rintro _ ⟨x, -, rfl⟩; exact (φ x).2) h1 ⟨p, hp, rfl⟩
    rw [interior_closedBall _ one_ne_zero] at h2
    exact mem_ball_zero_iff.1 h2
  intro h
  let y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hy : ‖y.1‖ = 1 := by simp [y]
  rcases h.ge (mem_univ y) with hm | hm
  · obtain ⟨v, x, hx⟩ := mem_iUnion.1 hm
    obtain ⟨φ, h1, h2⟩ := T.exists_extend_ball v
    exact (key (by simp) φ (h1 x.2)).ne (by rw [← h2, hx, hy])
  · obtain ⟨e, x, hx⟩ := mem_iUnion.1 hm
    obtain ⟨φ, h1, h2⟩ := T.exists_extend_tube e
    exact (key (F := EuclideanSpace ℝ (Fin n) × ℝ) (by simp) φ (p := (x.1, x.2))
      (h1 ⟨x.1.2, x.2.2⟩)).ne (by rw [← h2, hx, hy])

end General

/-! ### Handlebodies in three-manifolds -/

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {V E : Type*}

/-- The unit cylinder `D² × [0, 1]`, in the coordinates of the standard 1-handle `B¹ × B²`. -/
noncomputable def cylinder (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * p.2 - 1, p.1.1 0, p.1.1 1]

/-- The disc coordinates of a point of the cylinder. -/
theorem norm_sq_fst (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval) :
    ‖p.1.1‖ ^ 2 = cylinder p 1 ^ 2 + cylinder p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, cylinder, Fin.sum_univ_two]

/-- These coordinates of space. -/
noncomputable def cylinderHomeomorph :
    EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[2 * p.2 - 1, p.1 0, p.1 1]
  invFun q := (!₂[q 1, q 2], (q 0 + 1) / 2)
  left_inv p := by
    refine Prod.ext (PiLp.ext fun i => ?_) (by simp)
    fin_cases i <;> rfl
  right_inv q := by
    ext i
    fin_cases i
    exacts [by simp; ring, rfl, rfl]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The unit cylinder is mapped onto the standard 1-handle. -/
theorem range_cylinder : range cylinder = oneHandle := by
  ext q
  rw [GraphHandlebody.Sanity.mem_oneHandle_iff, abs_le]
  constructor
  · rintro ⟨p, rfl⟩
    have h := mem_closedBall_zero_iff.1 p.1.2
    have h0 : cylinder p 0 = 2 * p.2 - 1 := rfl
    refine ⟨?_, norm_sq_fst p ▸ (sq_le_one_iff₀ (norm_nonneg _)).2 h⟩
    constructor <;> linarith [p.2.2.1, p.2.2.2]
  · rintro ⟨⟨h0, h1⟩, h⟩
    refine ⟨⟨⟨!₂[q 1, q 2], ?_⟩, ⟨(q 0 + 1) / 2, by constructor <;> linarith⟩⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using h
    · ext i
      fin_cases i <;> simp [cylinder]
      ring

/-- The unit cylinder is embedded. -/
theorem injective_cylinder : Function.Injective cylinder := by
  intro p q h
  have h0 : 2 * (p.2 : ℝ) - 1 = 2 * q.2 - 1 := congrArg (fun x => x 0) h
  have h1 : p.1.1 0 = q.1.1 0 := congrArg (fun x => x 1) h
  have h2 : p.1.1 1 = q.1.1 1 := congrArg (fun x => x 2) h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (by linarith))
  ext i
  fin_cases i
  exacts [h1, h2]

/-- The coordinates are continuous. -/
theorem continuous_cylinder : Continuous cylinder := by
  unfold cylinder
  fun_prop

/-- The image of a set under a 0-handle, seen as a map of the closed unit ball. -/
theorem image_ball (G : GraphHandlebody o V E) (v : V) (s : Set (EuclideanSpace ℝ (Fin 3)))
    (hs : s ⊆ closedBall 0 1) :
    (fun y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => G.ball v y) '' {y | y.1 ∈ s} =
      G.ball v '' s := by
  ext m
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hs hy⟩, hy, rfl⟩

/-- The image of a set under a 1-handle, seen as a map of the unit cylinder. -/
theorem image_tube (G : GraphHandlebody o V E) (e : E) (s : Set (EuclideanSpace ℝ (Fin 3)))
    (hs : s ⊆ oneHandle) : (fun p => G.tube e (cylinder p)) '' {p | cylinder p ∈ s} =
      G.tube e '' s := by
  ext m
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, rfl⟩ := range_cylinder.symm ▸ hs hq
    exact ⟨p, hq, rfl⟩

/-- A smooth handlebody in an oriented 3-manifold, presented by its handles, is a thickened graph
whose tubes have two-dimensional discs. -/
noncomputable def ofGraphHandlebody [T2Space M] (G : GraphHandlebody o V E) :
    GraphThickening 2 V E M where
  ends := G.ends
  ball v y := G.ball v y
  tube e p := G.tube e (cylinder p)
  finite_vertices := G.finite_vertices
  finite_edges := G.finite_edges
  isEmbedding_ball := by
    have := G.finite_vertices
    refine (Continuous.isClosedEmbedding (continuous_sigma fun v => ?_) ?_).isEmbedding
    · exact (GraphHandlebody.Sanity.continuousOn_ball G v).comp_continuous continuous_subtype_val
        fun y => y.2
    · rintro ⟨v, y⟩ ⟨w, z⟩ h
      obtain ⟨rfl, h'⟩ := G.ball_inj v w y y.2 z z.2 h
      rw [Subtype.ext h']
  isEmbedding_tube := by
    have := G.finite_edges
    have hc (p) : cylinder p ∈ oneHandle := range_cylinder ▸ mem_range_self p
    refine (Continuous.isClosedEmbedding (continuous_sigma fun e => ?_) ?_).isEmbedding
    · exact (GraphHandlebody.Sanity.continuousOn_tube G e).comp_continuous continuous_cylinder hc
    · rintro ⟨e, p⟩ ⟨f, q⟩ h
      obtain ⟨rfl, h'⟩ := G.tube_inj e f _ (hc p) _ (hc q) h
      rw [injective_cylinder h']
  exists_extend_ball v := by
    obtain ⟨φ, h1, h2⟩ := GraphThickening.exists_openPartialHomeomorph
      (G.isLocalDiffeomorphOn_ball v).isLocalHomeomorphOn (isCompact_closedBall _ _)
      fun x hx y hy h => (G.ball_inj v v x hx y hy h).2
    exact ⟨φ, h1, fun y => (congrFun h2 y).symm⟩
  exists_extend_tube e := by
    obtain ⟨φ, h1, h2⟩ := GraphThickening.exists_openPartialHomeomorph
      (G.isLocalDiffeomorphOn_tube e).isLocalHomeomorphOn
      GraphHandlebody.Sanity.isCompact_oneHandle fun x hx y hy h => (G.tube_inj e e x hx y hy h).2
    exact ⟨cylinderHomeomorph.transOpenPartialHomeomorph φ,
      fun p hp => h1 (range_cylinder ▸ ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), rfl⟩),
      fun p => (congrFun h2 _).symm⟩
  tube_end_mem e b x := by
    have hc (p) : cylinder p ∈ oneHandle := range_cylinder ▸ mem_range_self p
    obtain ⟨y, hy, h⟩ := G.tube_end_mem e b _ (hc (x, if b then 1 else 0)) (by
      cases b <;> norm_num [cylinder])
    exact ⟨⟨y, sphere_subset_closedBall hy⟩, mem_sphere_zero_iff_norm.1 hy, h⟩
  eq_zero_or_eq_one_of_tube_eq_ball e p v y h := by
    have hc (p) : cylinder p ∈ oneHandle := range_cylinder ▸ mem_range_self p
    have h1 : |2 * (p.2 : ℝ) - 1| = 1 := G.abs_eq_one_of_tube_eq_ball e v _ (hc p) y y.2 h
    rcases eq_or_eq_neg_of_abs_eq h1 with h2 | h2
    · exact Or.inr (Subtype.ext (show (p.2 : ℝ) = 1 by linarith))
    · exact Or.inl (Subtype.ext (show (p.2 : ℝ) = 0 by linarith))

/-- The regular neighbourhood is the handlebody. -/
theorem body_ofGraphHandlebody [T2Space M] (G : GraphHandlebody o V E) :
    (ofGraphHandlebody G).body = G.body := by
  have hb (v : V) : range ((ofGraphHandlebody G).ball v) = G.ball v '' closedBall 0 1 := by
    rw [← image_ball G v _ subset_rfl, ← image_univ]
    exact congrArg _ (eq_univ_of_forall fun y => y.2).symm
  have ht (e : E) : range ((ofGraphHandlebody G).tube e) = G.tube e '' oneHandle := by
    rw [← image_tube G e _ subset_rfl, ← image_univ]
    exact congrArg _ (eq_univ_of_forall fun p => range_cylinder ▸ mem_range_self p).symm
  simp only [GraphThickening.body, GraphHandlebody.body, hb, ht]

/-- The cocore of a 1-handle is the disc `{0} × B²`. -/
theorem cocore_ofGraphHandlebody [T2Space M] (G : GraphHandlebody o V E) (e : E) :
    (ofGraphHandlebody G).cocore e = G.tube e '' {p | p ∈ oneHandle ∧ p 0 = 0} := by
  refine Eq.trans ?_ (image_tube G e {p | p ∈ oneHandle ∧ p 0 = 0} fun _ => And.left)
  refine congrArg (fun s => (ofGraphHandlebody G).tube e '' s) (Set.ext fun p => ?_)
  have hp : cylinder p ∈ oneHandle := range_cylinder ▸ mem_range_self p
  change (p.2 : ℝ) = 1 / 2 ↔ cylinder p ∈ oneHandle ∧ 2 * (p.2 : ℝ) - 1 = 0
  rw [and_iff_right hp]
  constructor <;> intro h <;> linarith

/-- The core graph is the core of the handlebody. -/
theorem core_ofGraphHandlebody [T2Space M] (G : GraphHandlebody o V E) :
    (ofGraphHandlebody G).core = G.core := by
  have hc (b : Bool) (x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (hx : x.1 = 0) :
      cylinder (x, if b then 1 else 0) = EuclideanSpace.single 0 (if b then 1 else -1) := by
    ext i
    fin_cases i <;> cases b <;> norm_num [cylinder, hx]
  unfold GraphThickening.core GraphHandlebody.core
  congr 1
  · congr 1
    · ext m
      simp only [mem_iUnion, mem_range]
      refine exists_congr fun v => ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact congrArg (G.ball v) (Eq.symm hy)
      · rintro rfl
        exact ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl, rfl⟩
    · refine iUnion_congr fun e => Eq.trans ?_ (image_tube G e {p | p 0 ∈ closedBall 0 1 ∧
        !₂[p 1, p 2] = (0 : EuclideanSpace ℝ (Fin 2))} fun p hp => ⟨hp.1, ?_⟩)
      · refine congrArg (fun s => (ofGraphHandlebody G).tube e '' s) (Set.ext fun p => ?_)
        have hp : cylinder p ∈ oneHandle := range_cylinder ▸ mem_range_self p
        have h : !₂[cylinder p 1, cylinder p 2] = p.1.1 := by
          ext i
          fin_cases i <;> rfl
        change p.1.1 = 0 ↔ cylinder p 0 ∈ closedBall 0 1 ∧ !₂[cylinder p 1, cylinder p 2] = _
        rw [h, and_iff_right hp.1]
      · exact (congrArg (· ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hp.2).mpr
          (mem_closedBall_self zero_le_one)
  · ext m
    simp only [mem_iUnion]
    refine exists_congr fun e => exists_congr fun b => ⟨?_, ?_⟩
    · rintro ⟨z, ⟨x, y, hx, hy, hz⟩, rfl⟩
      have hy' : G.tube e (cylinder (x, if b then 1 else 0)) = G.ball (G.ends e b) y := hy
      obtain ⟨y', hy₁, hy₂⟩ := (ofGraphHandlebody G).tube_end_mem e b x
      obtain ⟨-, h⟩ := G.ball_inj _ _ y' y'.2 y y.2 (hy₂.trans hy)
      rw [segment_eq_image] at hz
      obtain ⟨s, hs, hz⟩ := hz
      refine ⟨y, mem_sphere_zero_iff_norm.2 (h ▸ hy₁), s, hs, ?_, congrArg (G.ball (G.ends e b)) ?_⟩
      · rw [← hy', hc b x hx]
      · simpa using hz.symm
    · rintro ⟨y, hy, s, hs, h, rfl⟩
      have hz : s • y ∈ segment ℝ 0 y := by
        rw [segment_eq_image]
        exact ⟨s, hs, by simp⟩
      have hb := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).segment_subset
        (mem_closedBall_self zero_le_one) (sphere_subset_closedBall hy) hz
      refine ⟨⟨s • y, hb⟩, ⟨⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨y, sphere_subset_closedBall hy⟩, rfl, ?_, hz⟩, rfl⟩
      exact (congrArg (G.tube e) (hc b _ rfl)).trans h.symm

end Smooth

/-- A solid torus in space, a thickened loop. -/
noncomputable def solidTorus : GraphThickening 2 Unit Unit (EuclideanSpace ℝ (Fin 3)) :=
  ofGraphHandlebody GraphHandlebody.Sanity.solidTorus

/-- The thickened loop is the circle of radius 2 around the vertical axis. -/
theorem core_solidTorus : solidTorus.core = {m | m 0 ^ 2 + m 1 ^ 2 = 4 ∧ m 2 = 0} :=
  (core_ofGraphHandlebody _).trans GraphHandlebody.Sanity.core_solidTorus

open SolidTorusModel in
/-- The cocore of the solid torus is a meridian disc: the disc of radius `1 / 2` around `(-2, 0, 0)`
in a vertical plane. -/
theorem cocore_solidTorus :
    solidTorus.cocore () = {m | m 1 = 0 ∧ (m 0 + 2) ^ 2 + m 2 ^ 2 ≤ 1 / 4} := by
  have h (p : EuclideanSpace ℝ (Fin 3)) (hp : p 0 = 0) :
      bend (stretch p) = !₂[p 1 / 2 - 2, 0, p 2 / 2] := by
    ext i
    fin_cases i <;> simp [bend, stretch, hp]
  refine (cocore_ofGraphHandlebody _ _).trans (Set.ext fun m => ⟨?_, ?_⟩)
  · rintro ⟨p, ⟨hp, h0⟩, rfl⟩
    change bend (stretch p) ∈ _
    have hp := (GraphHandlebody.Sanity.mem_oneHandle_iff.1 hp).2
    rw [h p h0]
    exact ⟨rfl, by change (p 1 / 2 - 2 + 2) ^ 2 + (p 2 / 2) ^ 2 ≤ 1 / 4; linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨!₂[0, 2 * (m 0 + 2), 2 * m 2], ⟨?_, rfl⟩, (h _ rfl).trans ?_⟩
    · refine GraphHandlebody.Sanity.mem_oneHandle_iff.2 ⟨by simp, ?_⟩
      change (2 * (m 0 + 2)) ^ 2 + (2 * m 2) ^ 2 ≤ 1
      linarith
    · ext i
      fin_cases i <;> simp [h1]

end Published2.GraphThickeningSanity
