/-
The links of the points of a simple polyhedron with boundary in the piecewise linear category.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.ConeCollapse
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces
import Canon.Topology.PiecewiseLinear.SimplePolyhedron.Proofs.Links

/-!
# Simple polyhedra with boundary and their links

A compact polyhedron is a simple polyhedron, boundary allowed, exactly when the link of each of its
points is one of five graphs: a circle, a circle with a diameter, the edges of a tetrahedron, an arc
or three arcs with a common end.

## Main definitions

* `Geometry.SimplicialComplex.IsPLGraph ends L`: the set `L` is a graph drawn with piecewise affine
  arcs.

## Main results

* `Geometry.SimplicialComplex.isPLPointOfKind_iff_isPLGraph`: the points modelled on the apex of a
  cone over a graph are those whose link is this graph.
* `Geometry.SimplicialComplex.isPLSimplePolyhedron_iff_isPLGraph`: the links of the points of a
  simple polyhedron.
-/

noncomputable section

open Set Metric Topology Geometry SpineModel SpinePointKinds TetrahedralCone
open Canon Canon.Ends Canon.GluingSpines HandleCalculus
open Published2.SimpleLink Published2.Links.SpineComplex Published2.Links.SimpleLink

namespace Geometry.SimplicialComplex

variable {E V I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `L` is the graph with vertices `V`, edges `I` and the given ends, drawn with piecewise
affine arcs that meet only in their ends. -/
def IsPLGraph (ends : I → V × V) (L : Set E) : Prop :=
  ∃ (p : V → E) (γ : I → ℝ → E), IsDrawing ends p γ ∧
    (∀ i, IsPiecewiseAffineOn (γ i) (Icc (-1) 1)) ∧ L = ⋃ i, γ i '' Icc (-1) 1

/-! ### The two models at the boundary -/

/-- The edge of the half disc, apart from the diameter, is an arc. -/
theorem isPLGraph_halfDisc : IsPLGraph (fun _ : Fin 1 ↦ ((0, 1) : Fin 2 × Fin 2))
    {y : Fin 3 → ℝ | (y ∈ discPlane ∧ 0 ≤ y 0) ∧ ‖y‖ = 1} := by
  have hval : ∀ u : ℝ, beside u • ![1, 0, 0] + along u • ![0, 1, 0] =
      (![beside u, along u, 0] : Fin 3 → ℝ) := fun u ↦ by
    funext l
    fin_cases l <;> simp
  have hnorm : ∀ y : Fin 3 → ℝ, y 2 = 0 → 0 ≤ y 0 → ‖y‖ = max |y 1| (y 0) := fun y h2 h0 ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_right h0)).2 fun l ↦ ?_)
      (max_le (norm_le_pi_norm y 1) ((le_abs_self _).trans (norm_le_pi_norm y 0)))
    fin_cases l
    · simp [abs_of_nonneg h0]
    · simp
    · simp [h2, h0]
  have hc : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : ℝ ↦ c) (Icc (-1) 1) := fun c ↦
    isPiecewiseAffineOn_const c _
  refine ⟨![![0, -1, 0], ![0, 1, 0]],
    fun _ u ↦ beside u • ![1, 0, 0] + along u • ![0, 1, 0],
    ⟨fun i j h ↦ ?_, fun _ ↦ ?_, fun _ u hu v hv h ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩, fun _ ↦ isPiecewiseAffineOn_combination
      ((hc _).min (isPiecewiseAffineOn_sub (hc _)
        (isPiecewiseAffineOn_const_mul 2 (isPiecewiseAffineOn_abs _))))
      ((hc _).max ((hc _).min (isPiecewiseAffineOn_const_mul 2
        (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) _)))) _ _, ?_⟩
  · have := congrFun h 1
    fin_cases i <;> fin_cases j <;> simp at this ⊢ <;> norm_num at this
  · unfold along beside
    fun_prop
  · simp only [hval] at h
    exact eq_of_along_beside (congrFun h 1) (congrFun h 0) hu hv
  · simp [along, beside]
  · simp [along, beside]
  · ext y
    simp only [hval, mem_iUnion, mem_image, exists_const]
    constructor
    · rintro ⟨⟨h2, h0⟩, hy⟩
      rw [hnorm y h2 h0] at hy
      obtain ⟨u, hu, h1, h3⟩ := exists_along_beside h0 hy
      refine ⟨u, hu, ?_⟩
      rw [h1, h3]
      funext l
      fin_cases l
      exacts [rfl, rfl, h2.symm]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨rfl, beside_nonneg hu⟩, ?_⟩
      rw [hnorm _ rfl (beside_nonneg hu)]
      exact max_along_beside u

/-- The edge of the end of a triple line, apart from the three segments at the end, is a tripod. -/
theorem isPLGraph_tripleLineEnd : IsPLGraph (fun k : Fin 3 ↦ ((0, k.succ) : Fin 4 × Fin 4))
    {y : Fin 3 → ℝ | (y ∈ tripleSpace ∧ 0 ≤ y 0) ∧ ‖y‖ = 1} := by
  have hc : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : ℝ ↦ c) (Icc (-1) 1) := fun c ↦
    isPiecewiseAffineOn_const c _
  have hid : IsPiecewiseAffineOn (fun u : ℝ ↦ u) (Icc (-1) 1) :=
    isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) _
  have h0 : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ min 1 (1 - u) ∧ 0 ≤ min 1 (1 + u) := fun u hu ↦
    ⟨le_min zero_le_one (by linarith [hu.2]), le_min zero_le_one (by linarith [hu.1])⟩
  have heq : ∀ {u v : ℝ}, min 1 (1 - u) = min 1 (1 - v) → min 1 (1 + u) = min 1 (1 + v) →
      u = v := fun {u v} h h' ↦ by
    rcases min_cases 1 (1 - u) with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
      rcases min_cases 1 (1 - v) with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
      rcases min_cases 1 (1 + u) with ⟨e3, h3⟩ | ⟨e3, h3⟩ <;>
      rcases min_cases 1 (1 + v) with ⟨e4, h4⟩ | ⟨e4, h4⟩ <;> grind
  refine ⟨![![1, 0, 0], wingEnd 0, wingEnd 1, wingEnd 2],
    fun k u ↦ min 1 (1 - u) • ![1, 0, 0] + min 1 (1 + u) • wingEnd k,
    ⟨fun i j h ↦ ?_, fun k ↦ ?_, fun k u hu v hv h ↦ heq ?_ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun i j hij u hu v hv h ↦ ?_⟩, fun k ↦ isPiecewiseAffineOn_combination
      ((hc _).min (isPiecewiseAffineOn_sub (hc _) hid))
      ((hc _).min (isPiecewiseAffineOn_add (hc _) hid)) _ _, ?_⟩
  · have h1 := congrFun h 0
    have h2 := congrFun h 1
    have h3 := congrFun h 2
    fin_cases i <;> fin_cases j <;> simp [wingEnd] at h1 h2 h3 ⊢
  · fun_prop
  · have := congrFun h 0
    rwa [apply_zero_wing, apply_zero_wing] at this
  · have := congrArg (wingCoord k) h
    rwa [wingCoord_wing _ (h0 u hu).2, wingCoord_wing _ (h0 v hv).2, if_pos rfl, if_pos rfl] at this
  · simp
  · fin_cases k <;> simp
  · have := congrArg (wingCoord i) h
    rw [wingCoord_wing _ (h0 u hu).2, wingCoord_wing _ (h0 v hv).2, if_pos rfl, if_neg hij] at this
    rcases min_choice 1 (1 + u) with h' | h' <;> rw [h'] at this
    · exact absurd this one_ne_zero
    · exact .inl (by linarith)
  · ext y
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨⟨t, k, s, hs, rfl⟩, ht⟩, hy⟩
      rw [apply_zero_wing] at ht
      rw [norm_wing t hs, abs_of_nonneg ht] at hy
      have ht1 : t ≤ 1 := hy ▸ le_max_left _ _
      have hs1 : s ≤ 1 := hy ▸ le_max_right _ _
      refine ⟨k, s - t, ⟨by linarith, by linarith⟩, ?_⟩
      rcases max_choice t s with h | h <;> rw [h] at hy <;> subst hy
      · rw [min_eq_left (by linarith), add_sub_cancel, min_eq_right hs1]
      · rw [sub_sub_cancel, min_eq_right ht1, min_eq_left (by linarith)]
    · rintro ⟨k, u, hu, rfl⟩
      refine ⟨⟨⟨_, k, _, (h0 u hu).2, rfl⟩, by rw [apply_zero_wing]; exact (h0 u hu).1⟩, ?_⟩
      rw [norm_wing _ (h0 u hu).2, abs_of_nonneg (h0 u hu).1]
      rcases le_total 0 u with h | h
      · rw [min_eq_left (b := 1 + u) (by linarith)]
        exact max_eq_right (min_le_left _ _)
      · rw [min_eq_left (b := 1 - u) (by linarith)]
        exact max_eq_left (min_le_left _ _)

/-! ### Links and models -/

/-- A piecewise-affine bijection carries drawn graphs to drawn graphs. -/
theorem IsPLGraph.of_bijOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ends : I → V × V}
    (hends : ∀ v, ∃ i, (ends i).1 = v ∨ (ends i).2 = v) {L : Set E} {L' : Set F} {q : E → F}
    (hq : IsPiecewiseAffineBijOn q L L') (h : IsPLGraph ends L) : IsPLGraph ends L' := by
  obtain ⟨p, γ, hγ, hPL, rfl⟩ := h
  have hsub : ∀ i, MapsTo (γ i) (Icc (-1) 1) (⋃ i, γ i '' Icc (-1) 1) := fun i u hu ↦
    mem_iUnion.2 ⟨i, u, hu, rfl⟩
  have hp : ∀ v, p v ∈ ⋃ i, γ i '' Icc (-1) 1 := fun v ↦ by
    obtain ⟨i, rfl | rfl⟩ := hends v
    exacts [hγ.start i ▸ hsub i (by simp), hγ.stop i ▸ hsub i (by simp)]
  refine ⟨q ∘ p, fun i ↦ q ∘ γ i, ⟨fun v w h ↦ hγ.injective (hq.bijOn.injOn (hp v) (hp w) h),
    fun i ↦ hq.isPiecewiseAffineOn.1.comp (hγ.continuousOn i) (hsub i),
    fun i ↦ hq.bijOn.injOn.comp (hγ.injOn i) (hsub i), fun i ↦ congrArg q (hγ.start i),
    fun i ↦ congrArg q (hγ.stop i), fun i j hij u hu v hv h ↦ hγ.meet i j hij u hu v hv
      (hq.bijOn.injOn (hsub i hu) (hsub j hv) h)⟩,
    fun i ↦ hq.isPiecewiseAffineOn.comp (hPL i) (hsub i), ?_⟩
  rw [← hq.bijOn.image_eq, image_iUnion]
  exact iUnion_congr fun i ↦ (image_comp _ _ _).symm

variable [FiniteDimensional ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E} {x : E}

/-- **Points and their links**: a vertex is modelled on the apex of a cone over a graph exactly when
its link is this graph. -/
theorem isPLPointOfKind_iff_isPLGraph [Finite I] [Nonempty I] (hK : K.faces.Finite)
    (hx : {x} ∈ K.faces) {C m : Set (Fin 3 → ℝ)} (hm : IsCompactPolyhedron m)
    (hmC : m = C ∩ closedBall 0 1) (hCs : ∀ y ∈ C, ∀ s : ℝ, 0 ≤ s → s • y ∈ C) {ends : I → V × V}
    (hends : ∀ v, ∃ i, (ends i).1 = v ∨ (ends i).2 = v)
    (hC : IsPLGraph ends {y ∈ C | ‖y‖ = 1}) :
    IsPLPointOfKind K.space m x ↔ IsPLGraph ends (K.link {x}).space := by
  classical
  constructor
  swap
  · obtain ⟨p, δ, hδ, hδPL, hδC⟩ := hC
    rintro ⟨p', γ, hγ, hγPL, hγK⟩
    exact isPLPointOfKind_of_drawing hK hx hm hmC hCs hδ hδPL hδC hγ hγPL hγK
  rintro ⟨g, hg, rfl, hgK, hgn⟩
  have hS : C ∩ sphere 0 1 = {y ∈ C | ‖y‖ = 1} := by
    ext y
    simp
  have hI : IsCompactPolyhedron (Icc (-1 : ℝ) 1) := by
    rw [← segment_eq_Icc (by norm_num), ← convexHull_pair]
    exact isCompactPolyhedron_convexHull (toFinite _)
  have hpoly : IsCompactPolyhedron (C ∩ sphere 0 1) ∧ (C ∩ sphere 0 1).Nonempty := by
    obtain ⟨p, δ, hδ, hδPL, hδC⟩ := hC
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [hS, hδC]
    exact ⟨isCompactPolyhedron_iUnion fun i ↦ isCompactPolyhedron_image hI (hδPL i),
      δ i 0, mem_iUnion.2 ⟨i, 0, by simp, rfl⟩⟩
  obtain ⟨⟨T, hT, hTs⟩, hne⟩ := hpoly
  have hrad : IsRadialBase 0 T.space := isRadialBase_of_subset_sphere (hTs ▸ inter_subset_right)
  obtain ⟨A, hA, hAs⟩ := Shadow.exists_coneComplex hrad
  have hAf : A.faces.Finite := by
    rw [hA]
    refine hT.union (((hT.insert ∅).image (insert 0)).subset ?_)
    rintro t ⟨s, hs, rfl⟩
    exact mem_image_of_mem _ (hs.symm.imp id id)
  have h0A : {0} ∈ A.faces := hA ▸ .inr ⟨∅, .inr rfl, by simp⟩
  have hlink : A.link {0} = T := by
    refine Geometry.SimplicialComplex.ext (Set.ext fun t ↦ ?_)
    show (t ∈ A.faces ∧ Disjoint {0} t ∧ {0} ∪ t ∈ A.faces) ↔ t ∈ T.faces
    rw [hA, Finset.disjoint_singleton_left, ← Finset.insert_eq]
    constructor
    · rintro ⟨ht | ⟨s, -, rfl⟩, h0t, -⟩
      exacts [ht, absurd (Finset.mem_insert_self 0 s) h0t]
    · exact fun ht ↦ ⟨.inl ht, fun h ↦ hrad.1 (T.convexHull_subset_space ht
        (subset_convexHull ℝ _ h)), .inr ⟨t, .inl ht, rfl⟩⟩
  have h0m : (0 : Fin 3 → ℝ) ∈ m := by
    obtain ⟨y, hy, -⟩ := hne
    exact hmC ▸ ⟨by simpa using hCs y hy 0 le_rfl, by simp⟩
  have hAm : A.space = m := by
    rw [hAs, hTs, coneOver_inter_sphere hCs hne, ← hmC, insert_eq_of_mem h0m]
  obtain ⟨B, hB, hBs⟩ := isCompactPolyhedron_image hm
    (Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hg)
  obtain ⟨q, hq⟩ := exists_link_bijOn_of_germ (f := g) hAf hB hAf hK
    (hAm ▸ hBs ▸ ⟨Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hg, hg.1.bijOn_image⟩) h0A hx
    (.of_forall fun _ ↦ Iff.rfl) (by
      rw [hBs]
      filter_upwards [mem_nhdsWithin_iff_eventually.1 hgn] with y hy using ⟨hy, fun h ↦ hgK h⟩)
  rw [hlink, hTs, hS] at hq
  exact hC.of_bijOn hends hq

/-- **The links of the points of a simple polyhedron**: a nonempty compact polyhedron is a simple
polyhedron, boundary allowed, exactly when the link of each of its points, in every finite complex
over it with this point as a vertex, is a circle, a circle with a diameter, the graph of the edges
of a tetrahedron, an arc or three arcs with a common end. -/
theorem isPLSimplePolyhedron_iff_isPLGraph {X : Set E} :
    IsPLSimplePolyhedron X ↔ X.Nonempty ∧ IsCompactPolyhedron X ∧
      ∀ x ∈ X, ∀ K : SimplicialComplex ℝ E, K.faces.Finite → K.space = X → {x} ∈ K.faces →
        IsPLGraph (fun _ : Fin 2 ↦ ((0, 1) : Fin 2 × Fin 2)) (K.link {x}).space ∨
        IsPLGraph (fun _ : Fin 3 ↦ ((0, 1) : Fin 2 × Fin 2)) (K.link {x}).space ∨
        IsPLGraph (fun e : {e : Fin 4 × Fin 4 // e.1 < e.2} ↦ e.1) (K.link {x}).space ∨
        IsPLGraph (fun _ : Fin 1 ↦ ((0, 1) : Fin 2 × Fin 2)) (K.link {x}).space ∨
        IsPLGraph (fun k : Fin 3 ↦ ((0, k.succ) : Fin 4 × Fin 4)) (K.link {x}).space := by
  have hm : ∀ m ∈ Shadow.shadowModels, IsCompactPolyhedron m := fun m hm ↦
    (Shadow.isCompactPolyhedron_models hm).1
  have : Nonempty {e : Fin 4 × Fin 4 // e.1 < e.2} := ⟨⟨(0, 1), by decide⟩⟩
  have key : ∀ (K : SimplicialComplex ℝ E) (x : E), K.faces.Finite → {x} ∈ K.faces →
      ((IsPLPointOfKind K.space disc x ∨ IsPLPointOfKind K.space tripleLine x ∨
        IsPLPointOfKind K.space vertexCone x ∨ IsPLPointOfKind K.space halfDisc x ∨
          IsPLPointOfKind K.space tripleLineEnd x) ↔ _) := fun K x hK hx ↦
    or_congr (isPLPointOfKind_iff_isPLGraph hK hx (hm _ (.inl rfl)) disc_eq_discPlane
      (fun y hy s _ ↦ by simp [discPlane, show y 2 = 0 from hy]) (by decide)
      ⟨_, _, exists_drawing_disc.1, fun _ ↦ isPiecewiseAffineOn_bend _ _, exists_drawing_disc.2⟩) <|
    or_congr (isPLPointOfKind_iff_isPLGraph hK hx (hm _ (.inr (.inl rfl))) tripleLine_eq
      (fun _ ⟨t, k, s, hs, h⟩ c hc ↦ ⟨c * t, k, c * s, by positivity,
        by rw [h, smul_add, smul_smul, smul_smul]⟩) (by decide)
      ⟨_, _, exists_drawing_tripleLine.1, fun _ ↦ isPiecewiseAffineOn_bend _ _,
        exists_drawing_tripleLine.2⟩) <|
    or_congr (isPLPointOfKind_iff_isPLGraph hK hx (hm _ (.inr (.inr (.inl rfl)))) vertexCone_eq
      (fun y hy s hs ↦ smul_mem hs hy) (by decide)
      ⟨_, _, exists_drawing_vertexCone.1, fun _ ↦ isPiecewiseAffineOn_cornerEdge _ _,
        exists_drawing_vertexCone.2⟩) <|
    or_congr (isPLPointOfKind_iff_isPLGraph (C := {y | y ∈ discPlane ∧ 0 ≤ y 0}) hK hx
      (hm _ (.inr (.inr (.inr (.inl rfl)))))
      (by rw [halfDisc, disc_eq_discPlane]; exact ext fun _ ↦ and_right_comm)
      (fun y hy s hs ↦ ⟨by simp [discPlane, show y 2 = 0 from hy.1], mul_nonneg hs hy.2⟩)
      (by decide) isPLGraph_halfDisc)
    (isPLPointOfKind_iff_isPLGraph (C := {y | y ∈ tripleSpace ∧ 0 ≤ y 0}) hK hx
      (hm _ (.inr (.inr (.inr (.inr rfl)))))
      (by rw [tripleLineEnd, tripleLine_eq]; exact ext fun _ ↦ and_right_comm)
      (fun _ ⟨⟨t, k, s, hs, h⟩, h0⟩ c hc ↦ ⟨⟨c * t, k, c * s, by positivity,
        by rw [h, smul_add, smul_smul, smul_smul]⟩, mul_nonneg hc h0⟩) (by decide)
      isPLGraph_tripleLineEnd)
  constructor
  · rintro ⟨hne, hX, h⟩
    refine ⟨hne, hX, ?_⟩
    rintro x hx K hK rfl hxK
    exact (key K x hK hxK).1 (h x hx)
  · rintro ⟨hne, hX, h⟩
    refine ⟨hne, hX, fun x hx ↦ ?_⟩
    obtain ⟨K, hK, rfl⟩ := hX
    obtain ⟨K', hK', hs, hxK'⟩ := exists_subdivision_vertex hK hx
    rw [← hs]
    exact (key K' x hK' hxK').2 (h x hx K' hK' hs hxK')

end Geometry.SimplicialComplex
