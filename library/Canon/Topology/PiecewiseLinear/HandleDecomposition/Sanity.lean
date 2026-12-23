/-
Tests of handle decompositions.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Sanity
import Canon.Topology.PiecewiseLinear.HandleDecomposition
import Canon.Lemmas.SimplicialComplex.ThreeBranches
import Canon.Lemmas.Topology.PiecewiseLinear.CircleArcs
import Canon.Lemmas.Topology.PiecewiseLinear.SphereHandles
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.SegmentManifold
import Canon.Lemmas.Topology.SpineModels.AbstractLinks

/-!
# Sanity tests for `HasHandleDecomposition`

The empty manifold needs no handle, a segment is one `0`-handle, and a longer segment is two
`0`-handles joined by a `1`-handle; two points are two `0`-handles of dimension zero.  A circle is
a `0`-handle and a `1`-handle, the sphere a `0`-handle and a `2`-handle, and an annulus two
`0`-handles joined by two `1`-handles.  A nonempty manifold has a handle of index `0`, no index
exceeds the dimension, a circle is no union of `0`-handles, and neither a point nor the letter T is
a manifold of dimension one.  A handle is attached along the product of the boundary of its first
factor with the whole of the second, and an allowed index need not occur.
-/

namespace HandleDecompositionSanity

open Set Geometry.SimplicialComplex Geometry

/-- The affine map `p ↦ a * p 0 + b` of the interval `[-1, 1]` to the line. -/
theorem isPLEmbeddingOn_interval {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    IsPLEmbeddingOn (Icc (-1 : Fin 1 → ℝ) 1) fun p => a * p 0 + b := by
  convert isPLEmbeddingOn_affine (isCompactPolyhedron_Icc (-1 : Fin 1 → ℝ) 1)
    (a • (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ _ b)
    (fun p _ q _ h => funext fun i => ?_) using 0
  · rfl
  · rw [Fin.eq_zero i]
    simpa [ha] using h

/-- The image of the interval under such a map. -/
theorem image_interval {a b : ℝ} (ha : 0 < a) :
    (fun p : Fin 1 → ℝ => a * p 0 + b) '' Icc (-1) 1 = Icc (b - a) (b + a) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h1 : -1 ≤ p 0 := hp.1 0
    have h2 : p 0 ≤ 1 := hp.2 0
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ => (x - b) / a, ⟨fun i => ?_, fun i => ?_⟩, by field_simp; ring⟩
    · rw [Pi.neg_apply, Pi.one_apply, le_div_iff₀ ha]; linarith
    · rw [Pi.one_apply, div_le_iff₀ ha]; linarith

theorem attachingRegion_zero (n : ℕ) : attachingRegion n 0 = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ h => (Nat.not_lt_zero _) h.2.choose_spec.1

theorem mem_attachingRegion_one (p : Fin 1 → ℝ) :
    p ∈ attachingRegion 1 1 ↔ p 0 = -1 ∨ p 0 = 1 := by
  constructor
  · rintro ⟨-, k, -, hk⟩
    rw [Fin.eq_zero k] at hk
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hk with h | h
    exacts [Or.inr h, Or.inl h]
  · intro h
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, 0, by simp, ?_⟩
    · rw [Fin.eq_zero i]; rcases h with h | h <;> simp [h]
    · rw [Fin.eq_zero i]; rcases h with h | h <;> simp [h]
    · rcases h with h | h <;> simp [h]

/-- The empty manifold has a decomposition with no handles. -/
theorem hasHandleDecomposition_empty (n : ℕ) :
    HasHandleDecomposition (ofPoints (∅ : Set ℝ)) n ∅ :=
  ⟨0, fun _ => ofPoints ∅, space_ofPoints _, rfl, fun _ => ⟨(finite_faces_ofPoints_iff _).2
    finite_empty, fun v hv => by
      obtain ⟨x, hx, -⟩ := mem_vertices.1 hv
      exact hx.elim⟩, fun j => j.elim0⟩

/-- A segment is one handle of index `0`. -/
theorem hasHandleDecomposition_segment :
    HasHandleDecomposition (realSegment (-1) 1 (by norm_num)) 1 {0} := by
  refine ⟨1, ![ofPoints ∅, realSegment (-1) 1 (by norm_num)], by simp [space_ofPoints], rfl,
    fun j => ?_, fun j => ⟨0, rfl, Nat.zero_le _, fun p => 1 * p 0 + 0, ?_, ?_, ?_, ?_⟩⟩
  · fin_cases j
    · exact ⟨(finite_faces_ofPoints_iff _).2 finite_empty, fun v hv => by
        obtain ⟨x, hx, -⟩ := mem_vertices.1 hv
        exact hx.elim⟩
    · exact isCombinatorialManifoldWithBoundary_realSegment (by norm_num)
  · exact isPLEmbeddingOn_interval 0 one_ne_zero
  · fin_cases j
    simp only [Fin.zero_eta, Fin.castSucc_zero, Matrix.cons_val_zero, space_ofPoints, empty_union,
      Fin.succ_zero_eq_one, Matrix.cons_val_one, space_realSegment]
    rw [image_interval one_pos]
    norm_num
  · fin_cases j
    simp [space_ofPoints, attachingRegion_zero]
  · simp [attachingRegion_zero]

/-- Two `0`-handles and a `1`-handle between them make a segment. -/
theorem hasHandleDecomposition_joinedSegment :
    HasHandleDecomposition (realSegment (-3) 3 (by norm_num)) 1 {0, 1} := by
  let A : SimplicialComplex ℝ ℝ := realSegment (-3) (-1) (by norm_num)
  let B : SimplicialComplex ℝ ℝ := twoSegments (-3) (-1) 1 3 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨3, ![ofPoints ∅, A, B, realSegment (-3) 3 (by norm_num)], by simp [space_ofPoints], rfl,
    fun j => ?_, fun j => ?_⟩
  · fin_cases j
    · exact ⟨(finite_faces_ofPoints_iff _).2 finite_empty, fun v hv => by
        obtain ⟨x, hx, -⟩ := mem_vertices.1 hv
        exact hx.elim⟩
    · exact isCombinatorialManifoldWithBoundary_realSegment (by norm_num)
    · exact isCombinatorialManifoldWithBoundary_twoSegments (by norm_num) (by norm_num) (by norm_num)
    · exact isCombinatorialManifoldWithBoundary_realSegment (by norm_num)
  fin_cases j
  · refine ⟨0, Or.inl rfl, Nat.zero_le _, fun p => 1 * p 0 + -2,
      isPLEmbeddingOn_interval _ one_ne_zero, ?_, ?_, by simp [attachingRegion_zero]⟩
    · simp only [Fin.zero_eta, Fin.castSucc_zero, Matrix.cons_val_zero, space_ofPoints,
        empty_union, Fin.succ_zero_eq_one, Matrix.cons_val_one, A, space_realSegment]
      rw [image_interval one_pos]
      norm_num
    · simp [space_ofPoints, attachingRegion_zero]
  · refine ⟨0, Or.inl rfl, Nat.zero_le _, fun p => 1 * p 0 + 2,
      isPLEmbeddingOn_interval _ one_ne_zero, ?_, ?_, by simp [attachingRegion_zero]⟩
    · show A.space ∪ _ = B.space
      rw [image_interval one_pos, space_realSegment, space_twoSegments]
      norm_num
    · show A.space ∩ _ = _
      rw [image_interval one_pos, space_realSegment, attachingRegion_zero, image_empty]
      exact eq_empty_iff_forall_notMem.2 fun x hx => by linarith [hx.1.2, hx.2.1]
  · refine ⟨1, Or.inr rfl, le_rfl, fun p => 1 * p 0 + 0,
      isPLEmbeddingOn_interval _ one_ne_zero, ?_, ?_, ?_⟩
    · show B.space ∪ _ = (realSegment (-3 : ℝ) 3 (by norm_num)).space
      rw [image_interval one_pos, space_realSegment, space_twoSegments]
      ext x
      simp only [mem_union, mem_Icc]
      constructor
      · rintro ((h | h) | h) <;> constructor <;> linarith [h.1, h.2]
      · intro h
        rcases le_total x (-1) with h1 | h1
        · exact Or.inl (Or.inl ⟨h.1, h1⟩)
        rcases le_total 1 x with h2 | h2
        · exact Or.inl (Or.inr ⟨h2, h.2⟩)
        · exact Or.inr ⟨by linarith, by linarith⟩
    · show B.space ∩ _ = _
      rw [image_interval one_pos, space_twoSegments]
      ext x
      simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_attachingRegion_one]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact ⟨fun _ => -1, Or.inl rfl, by simp; linarith⟩
        · exact ⟨fun _ => 1, Or.inr rfl, by simp; linarith⟩
      · rintro ⟨p, hp, rfl⟩
        rcases hp with hp | hp <;> norm_num [hp]
    · rintro _ ⟨p, hp, rfl⟩
      refine mem_space_iff.2 ⟨{1 * p 0 + 0}, ⟨?_, {1 * p 0 + 0}, ?_, subset_rfl, rfl, ?_⟩, by simp⟩
      all_goals rcases (mem_attachingRegion_one p).1 hp with hp | hp
      · exact ⟨Finset.singleton_nonempty _, Or.inl (by norm_num [hp])⟩
      · exact ⟨Finset.singleton_nonempty _, Or.inr (by norm_num [hp])⟩
      · exact ⟨Finset.singleton_nonempty _, Or.inl (by norm_num [hp])⟩
      · exact ⟨Finset.singleton_nonempty _, Or.inr (by norm_num [hp])⟩
      · refine ⟨{-3, -1}, ⟨⟨⟨-3, by simp⟩, Or.inl subset_rfl⟩, by norm_num [hp],
          Finset.card_pair (by norm_num)⟩, fun w ⟨⟨hne, hw⟩, hu, hc⟩ => ?_⟩
        have hm : (-1 : ℝ) ∈ w := hu (by norm_num [hp])
        rcases hw with hw | hw
        · exact Finset.eq_of_subset_of_card_le hw (by simp [hc])
        · have := hw hm
          norm_num at this
      · refine ⟨{1, 3}, ⟨⟨⟨1, by simp⟩, Or.inr subset_rfl⟩, by norm_num [hp],
          Finset.card_pair (by norm_num)⟩, fun w ⟨⟨hne, hw⟩, hu, hc⟩ => ?_⟩
        have hm : (1 : ℝ) ∈ w := hu (by norm_num [hp])
        rcases hw with hw | hw
        · have := hw hm
          norm_num at this
        · exact Finset.eq_of_subset_of_card_le hw (by simp [hc])

/-- In dimension zero two points are two handles of index `0`. -/
theorem hasHandleDecomposition_points :
    HasHandleDecomposition (ofPoints ({0, 1} : Set ℝ)) 0 {0} := by
  refine ⟨2, ![ofPoints ∅, ofPoints {0}, ofPoints {0, 1}], by simp [space_ofPoints], rfl,
    fun j => ?_, fun j => ?_⟩
  · fin_cases j <;> exact isCombinatorialManifoldWithBoundary_zero_ofPoints (by simp)
  · have himg : ∀ c : ℝ, (fun _ : Fin 0 → ℝ => c) '' Icc (-1) 1 = {c} := fun c => by
      ext x
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, h.symm⟩⟩
    have hemb : ∀ c : ℝ, IsPLEmbeddingOn (Icc (-1 : Fin 0 → ℝ) 1) fun _ => c := fun c =>
      isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) (AffineMap.const ℝ _ c)
        fun p _ q _ _ => Subsingleton.elim p q
    fin_cases j
    · exact ⟨0, rfl, le_rfl, _, hemb 0, by simp [space_ofPoints],
        by simp [attachingRegion_zero, space_ofPoints], by simp [attachingRegion_zero]⟩
    · exact ⟨0, rfl, le_rfl, _, hemb 1, by simp [space_ofPoints, pair_comm],
        by simp [attachingRegion_zero, space_ofPoints], by simp [attachingRegion_zero]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- An index that is allowed need not occur. -/
theorem hasHandleDecomposition_mono {W : SimplicialComplex ℝ E} {n : ℕ} {I J : Set ℕ}
    (h : HasHandleDecomposition W n I) (hIJ : I ⊆ J) : HasHandleDecomposition W n J := by
  obtain ⟨m, S, h0, hl, hS, hstep⟩ := h
  exact ⟨m, S, h0, hl, hS, fun j => (hstep j).imp fun _ => And.imp_left fun h => hIJ h⟩

/-- A nonempty manifold has a handle of index `0`. -/
theorem zero_mem_of_hasHandleDecomposition {W : SimplicialComplex ℝ E} {n : ℕ} {I : Set ℕ}
    (h : HasHandleDecomposition W n I) (hW : W.space.Nonempty) : 0 ∈ I := by
  obtain ⟨m, S, h0, hl, -, hstep⟩ := h
  cases m with
  | zero =>
    rw [← hl, show Fin.last 0 = 0 from rfl, h0] at hW
    exact absurd rfl hW.ne_empty
  | succ m =>
    obtain ⟨i, hi, hin, f, -, -, -, hb⟩ := hstep 0
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hi
    · have h1 : (1 : Fin n → ℝ) ∈ attachingRegion n i :=
        ⟨⟨fun _ => by simp, le_rfl⟩, ⟨0, hpos.trans_le hin⟩, hpos, abs_one⟩
      obtain ⟨s, hs, hs'⟩ := mem_space_iff.1 (hb ⟨_, h1, rfl⟩)
      have := (S (Fin.castSucc 0)).convexHull_subset_space hs.1 hs'
      rw [Fin.castSucc_zero, h0] at this
      exact this.elim

theorem not_hasHandleDecomposition_segment :
    ¬HasHandleDecomposition (realSegment (-1) 1 (by norm_num)) 1 {1} := fun h =>
  absurd (zero_mem_of_hasHandleDecomposition h (by rw [space_realSegment]; simp))
    (by simp)

/-- No handle has index above the dimension. -/
theorem not_hasHandleDecomposition_point :
    ¬HasHandleDecomposition (ofPoints ({0} : Set ℝ)) 0 {1} := fun h =>
  absurd (zero_mem_of_hasHandleDecomposition h (by simp [space_ofPoints])) (by simp)

/-- A point is no manifold of dimension one, though it lies in a segment, which is a `0`-handle. -/
theorem not_hasHandleDecomposition_one_point (I : Set ℕ) :
    ¬HasHandleDecomposition (ofPoints ({0} : Set ℝ)) 1 I := by
  rintro ⟨m, S, h0, hl, -, hstep⟩
  rw [space_ofPoints] at hl
  cases m with
  | zero => exact (singleton_nonempty (0 : ℝ)).ne_empty (hl.symm.trans h0)
  | succ m =>
    obtain ⟨i, -, -, f, hf, hun, -, -⟩ := hstep (Fin.last m)
    rw [Fin.succ_last, hl] at hun
    have h1 : (1 : Fin 1 → ℝ) ∈ Icc (-1) 1 := ⟨fun _ => by simp, le_rfl⟩
    have h2 : (-1 : Fin 1 → ℝ) ∈ Icc (-1) 1 := ⟨le_rfl, fun _ => by simp⟩
    have h := congrFun (hf.1 h1 h2 ((hun.subset (Or.inr ⟨_, h1, rfl⟩)).trans
      (hun.subset (Or.inr ⟨_, h2, rfl⟩)).symm)) 0
    norm_num at h

/-- The letter T is no manifold, so that no handles of dimension one make it up. -/
theorem not_hasHandleDecomposition_three_segments {W : SimplicialComplex ℝ (ℝ × ℝ)}
    (hW : W.space = {p | p.2 = 0 ∧ |p.1| ≤ 1 ∨ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}) (I : Set ℕ) :
    ¬HasHandleDecomposition W 1 I := by
  rintro ⟨m, S, -, hl, hS, -⟩
  obtain ⟨c, hc⟩ := exists_hasThreeBranches_three_segments
  have h := (BasicSanity.isCombinatorialManifold_one_iff _).2.1 (hS (Fin.last m))
  exact not_hasThreeBranches_space h.1 h.2 _ (hc.map (Homeomorph.setCongr (hl.trans hW).symm))

/-- A circle is no union of disjoint handles of index `0`. -/
theorem not_hasHandleDecomposition_circle : ¬HasHandleDecomposition triangleCircle 1 {0} := by
  rintro ⟨m, S, h0, hl, hman, hstep⟩
  cases m with
  | zero =>
    have hx := segment_subset_triangleCircle 0 0 (left_mem_segment ℝ _ _)
    rw [← hl, show Fin.last 0 = 0 from rfl, h0] at hx
    exact hx.elim
  | succ m =>
    obtain ⟨i, rfl, -, f, hf, hun, hint, -⟩ := hstep (Fin.last m)
    rw [Fin.succ_last, hl] at hun
    rw [attachingRegion_zero, image_empty] at hint
    set A := (S (Fin.last m).castSucc).space
    have hA : IsClosed A := (isCompact_space_of_finite_faces (hman _).1).isClosed
    have hH : IsClosed (f '' Icc (-1) 1) :=
      (isCompact_Icc.image_of_continuousOn hf.continuousOn).isClosed
    -- a connected part of the circle that meets the handle lies in it
    have key : ∀ C ⊆ triangleCircle.space, IsPreconnected C → (C ∩ f '' Icc (-1) 1).Nonempty →
        C ⊆ f '' Icc (-1) 1 := fun C hC hpre ⟨y, hyC, hy⟩ x hx => by
      by_contra hxf
      have hxA : x ∈ A := (hun.symm.subset (hC hx)).resolve_right hxf
      obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 hpre A _ hA hH
        (fun z hz => hun.symm.subset (hC hz)) ⟨x, hx, hxA⟩ ⟨y, hyC, hy⟩
      exact hint.subset hz
    have hy : f 0 ∈ triangleCircle.space :=
      hun.subset (Or.inr ⟨0, ⟨fun _ => by simp, fun _ => by simp⟩, rfl⟩)
    obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
    have hsub := key _ (triangleCircle.convexHull_subset_space hs)
      (convex_convexHull ℝ _).isPreconnected ⟨f 0, hys, 0, ⟨fun _ => by simp, fun _ => by simp⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hs
    obtain ⟨v, hv⟩ : ∃ v : Fin 3, (Pi.single v 1 : Fin 3 → ℝ) ∈ f '' Icc (-1) 1 := by
      obtain ⟨w, hw, rfl⟩ := hu
      obtain ⟨v, hv⟩ := hw.1
      refine ⟨v, hsub (subset_convexHull ℝ _ (Finset.mem_coe.2 ?_))⟩
      refine Finset.mem_image.2 ⟨Finsupp.single v 1, Finset.mem_image_of_mem _ hv, ?_⟩
      ext l
      show (Finsupp.single v (1 : ℝ)) l = _
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    have hedge : ∀ a b : Fin 3, segment ℝ (Pi.single a (1 : ℝ)) (Pi.single b 1) ⊆
        f '' Icc (-1) 1 := by
      have hvert : ∀ a : Fin 3, (Pi.single a 1 : Fin 3 → ℝ) ∈ f '' Icc (-1) 1 := fun a =>
        key _ (segment_subset_triangleCircle v a) (convex_segment _ _).isPreconnected
          ⟨_, left_mem_segment ℝ _ _, hv⟩ (right_mem_segment ℝ _ _)
      exact fun a b => key _ (segment_subset_triangleCircle a b) (convex_segment _ _).isPreconnected
        ⟨_, left_mem_segment ℝ _ _, hvert a⟩
    -- the inverse of the handle would be injective on two paths with the same ends
    have hne : Nonempty (Fin 1 → ℝ) := ⟨0⟩
    let φ : (Fin 3 → ℝ) → ℝ := fun x => Function.invFunOn f (Icc (-1) 1) x 0
    have hφ : ContinuousOn φ (f '' Icc (-1) 1) :=
      (continuous_apply 0).comp_continuousOn (hf.continuousOn_invFunOn isCompact_Icc)
    have hinj : InjOn φ (f '' Icc (-1) 1) := fun x hx y hy h =>
      Function.invFunOn_injOn_image f _ hx hy (funext fun i => by rw [Fin.eq_zero i]; exact h)
    set p : Fin 3 → Fin 3 → ℝ := fun a => Pi.single a 1
    -- some vertex has its value between those of the other two
    obtain ⟨a, b, c, hab, hac, hbc, h1, h2⟩ : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        φ (p a) ≤ φ (p c) ∧ φ (p c) ≤ φ (p b) := by
      rcases le_total (φ (p 0)) (φ (p 1)) with h | h <;>
        rcases le_total (φ (p 1)) (φ (p 2)) with h' | h' <;>
        rcases le_total (φ (p 0)) (φ (p 2)) with h'' | h''
      all_goals first
        | exact ⟨0, 2, 1, by decide, by decide, by decide, by linarith, by linarith⟩
        | exact ⟨0, 1, 2, by decide, by decide, by decide, by linarith, by linarith⟩
        | exact ⟨1, 0, 2, by decide, by decide, by decide, by linarith, by linarith⟩
        | exact ⟨1, 2, 0, by decide, by decide, by decide, by linarith, by linarith⟩
        | exact ⟨2, 0, 1, by decide, by decide, by decide, by linarith, by linarith⟩
        | exact ⟨2, 1, 0, by decide, by decide, by decide, by linarith, by linarith⟩
    obtain ⟨z, hz, hzc⟩ := ((convex_segment (p a) (p b)).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (hφ.mono (hedge a b))) ⟨h1, h2⟩
    have hzc' := hinj (hedge a b hz) (hedge c c (left_mem_segment ℝ _ _)) hzc
    subst hzc'
    obtain ⟨s, t, -, -, -, hst⟩ := hz
    have := congrFun hst c
    simp [p, hac.symm, hbc.symm] at this

/-- Only the first `i` coordinates count: the middles of all four sides of the square are attached
for `i = 2`, those of the sides `p 0 = ±1` alone for `i = 1`. -/
theorem attachingRegion_square :
    ((![1, 0] : Fin 2 → ℝ) ∈ attachingRegion 2 2 ∧ (![0, 1] : Fin 2 → ℝ) ∈ attachingRegion 2 2) ∧
      (![1, 0] : Fin 2 → ℝ) ∈ attachingRegion 2 1 ∧
        (![0, 1] : Fin 2 → ℝ) ∉ attachingRegion 2 1 := by
  have h : (![1, 0] : Fin 2 → ℝ) ∈ Icc (-1) 1 ∧ (![0, 1] : Fin 2 → ℝ) ∈ Icc (-1) 1 :=
    ⟨⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp⟩,
      ⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp⟩⟩
  exact ⟨⟨⟨h.1, 0, by simp, by simp⟩, ⟨h.2, 1, by simp, by simp⟩⟩, ⟨h.1, 0, by simp, by simp⟩,
    fun ⟨_, k, hk, hk'⟩ => by fin_cases k <;> simp at hk hk'⟩

/-- The attaching region is the product of the boundary of the cube of dimension `i` with the whole
of the other cube. -/
theorem append_mem_attachingRegion_iff {i j : ℕ} (p : Fin i → ℝ) (q : Fin j → ℝ) :
    Fin.append p q ∈ attachingRegion (i + j) i ↔ p ∈ frontier (Icc (-1) 1) ∧ q ∈ Icc (-1) 1 := by
  have hf : p ∈ frontier (Icc (-1 : Fin i → ℝ) 1) ↔ p ∈ Icc (-1) 1 ∧ ∃ k, |p k| = 1 := by
    rw [isClosed_Icc.frontier_eq, mem_sdiff, ← pi_univ_Icc, interior_pi_set finite_univ]
    refine and_congr_right fun hp => ?_
    simp only [interior_Icc, mem_univ_pi, not_forall]
    refine exists_congr fun k => ?_
    have h := hp k (mem_univ k)
    simp only [Pi.neg_apply, Pi.one_apply, mem_Icc, mem_Ioo] at h ⊢
    rw [← abs_lt, not_lt]
    exact ⟨fun h' => le_antisymm (abs_le.2 h) h', ge_of_eq⟩
  have hc : Fin.append p q ∈ Icc (-1) 1 ↔ p ∈ Icc (-1) 1 ∧ q ∈ Icc (-1) 1 := by
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
    exact and_and_and_comm
  rw [hf, and_right_comm, ← hc]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    rwa [← Fin.append_left p q]
  · rintro ⟨k, h⟩
    exact ⟨Fin.castAdd j k, k.2, by rwa [Fin.append_left]⟩

/-- The sphere, as the boundary of a tetrahedron, is a `0`-handle with a `2`-handle attached along
its whole boundary circle. -/
theorem hasHandleDecomposition_sphere :
    HasHandleDecomposition (CoordinateSurface.realised CoordinateSurface.tetraFaces) 2 {0, 2} := by
  obtain ⟨hfacet, hcap⟩ := isPLEmbeddingOn_facetMap_capMap
  refine ⟨2, ![⊥, CoordinateSurface.realised CoordinateSurface.facetFaces,
    CoordinateSurface.realised CoordinateSurface.tetraFaces], space_bot, rfl, fun j => ?_,
    fun j => ?_⟩
  · fin_cases j
    · exact ⟨by simp [faces_bot], fun v hv => by simp [faces_bot, mem_vertices] at hv⟩
    · exact CoordinateSurface.isCombinatorialManifold_facet
    · exact CoordinateSurface.isCombinatorialManifold_tetra
  fin_cases j
  · exact ⟨0, Or.inl rfl, Nat.zero_le _, facetMap, hfacet, by simp [image_facetMap, space_bot],
      by simp [attachingRegion_zero, space_bot], by simp [attachingRegion_zero]⟩
  have hedge : ∀ p ∈ attachingRegion 2 2, capMap p ∈ (CoordinateSurface.realised
      CoordinateSurface.facetFaces).space ∧ (capMap p 0 = 0 ∨ capMap p 1 = 0 ∨ capMap p 2 = 0) := by
    intro p hp
    obtain ⟨h0, h1, h⟩ := weights_facts hp.1
    have hl := (least_eq_zero_iff hp.1).2 hp
    obtain ⟨i, hi⟩ := h.2 hp
    refine ⟨CoordinateSurface.mem_space_facet.2 ⟨fun i => ?_, ?_, by simp [capMap, hl]⟩, ?_⟩
    · fin_cases i <;> simp [capMap, hl, h0]
    · rw [Fin.sum_univ_four]
      simpa [capMap, hl] using h1
    · fin_cases i <;> simp at hi <;> simp [capMap, hl, hi]
  refine ⟨2, Or.inr rfl, le_rfl, capMap, hcap, ?_, ?_, ?_⟩
  · show (CoordinateSurface.realised CoordinateSurface.facetFaces).space ∪ _ =
      (CoordinateSurface.realised CoordinateSurface.tetraFaces).space
    rw [image_capMap]
    ext y
    rw [mem_union, CoordinateSurface.mem_space_facet, CoordinateSurface.mem_space_tetra,
      Set.mem_ofPred_eq, Fin.sum_univ_four]
    constructor
    · rintro (⟨h0, h1, h3⟩ | ⟨h0, h1, h | h | h⟩)
      exacts [⟨h0, h1, 3, h3⟩, ⟨h0, h1, 0, h⟩, ⟨h0, h1, 1, h⟩, ⟨h0, h1, 2, h⟩]
    · rintro ⟨h0, h1, i, hi⟩
      fin_cases i
      exacts [Or.inr ⟨h0, h1, Or.inl hi⟩, Or.inr ⟨h0, h1, Or.inr (Or.inl hi)⟩,
        Or.inr ⟨h0, h1, Or.inr (Or.inr hi)⟩, Or.inl ⟨h0, h1, hi⟩]
  · show (CoordinateSurface.realised CoordinateSurface.facetFaces).space ∩ _ = _
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hy, p, hp, rfl⟩
      refine ⟨p, (least_eq_zero_iff hp).1 ?_, rfl⟩
      simpa [capMap] using (CoordinateSurface.mem_space_facet.1 hy).2.2
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(hedge p hp).1, p, hp.1, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact edge_subset_boundary_facet (hedge p hp).1 (hedge p hp).2

/-- A circle is a `0`-handle with a `1`-handle attached at both ends; by
`not_hasHandleDecomposition_circle` it is no union of `0`-handles. -/
theorem hasHandleDecomposition_circle : HasHandleDecomposition triangleCircle 1 {0, 1} := by
  classical
  have hne : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ≠ Pi.single 1 1 := fun h => by
    simpa using congrFun h 0
  obtain ⟨h, hh, himg⟩ := exists_edge_arc hne
  obtain ⟨g, hg, gimg, gl, gr⟩ := exists_bent_arc
  refine ⟨2, ![ofPoints ∅, edgeComplex _ _ hne, triangleCircle], by simp [space_ofPoints], rfl,
    fun j => ?_, fun j => ?_⟩
  · fin_cases j
    · exact ⟨(finite_faces_ofPoints_iff _).2 finite_empty, fun v hv => by
        obtain ⟨x, hx, -⟩ := mem_vertices.1 hv
        exact hx.elim⟩
    · exact isCombinatorialManifoldWithBoundary_edgeComplex hne
    · exact isCombinatorialManifoldWithBoundary_triangleCircle
  fin_cases j
  · exact ⟨0, Or.inl rfl, Nat.zero_le _, h, hh, by simp [space_ofPoints, space_edgeComplex, himg],
      by simp [attachingRegion_zero, space_ofPoints], by simp [attachingRegion_zero]⟩
  have hends : g '' attachingRegion 1 1 = {Pi.single 1 1, Pi.single 0 1} := by
    ext x
    simp only [mem_image, mem_attachingRegion_one, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨p, hp | hp, rfl⟩
      · exact Or.inl ((congrArg g (funext fun i => by rw [Fin.eq_zero i]; exact hp)).trans gl)
      · exact Or.inr ((congrArg g (funext fun i => by rw [Fin.eq_zero i]; exact hp)).trans gr)
    · rintro (rfl | rfl)
      exacts [⟨_, Or.inl rfl, gl⟩, ⟨_, Or.inr rfl, gr⟩]
  refine ⟨1, Or.inr rfl, le_rfl, g, hg, ?_, ?_, ?_⟩
  · show (edgeComplex _ _ hne).space ∪ _ = triangleCircle.space
    rw [gimg, space_edgeComplex, ← union_assoc]
    exact Subset.antisymm (union_subset (union_subset (segment_subset_triangleCircle 0 1)
      (segment_subset_triangleCircle 1 2)) (segment_subset_triangleCircle 2 0))
      fun x hx => space_triangleCircle_subset hx
  · show (edgeComplex _ _ hne).space ∩ _ = _
    rw [gimg, space_edgeComplex, hends]
    ext x
    constructor
    · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, ⟨s, t, hs, ht, hst, e⟩ | ⟨s, t, hs, ht, hst, e⟩⟩
      · have h0 := congrFun e 0
        simp at h0
        simp [← h0, show b = 1 by linarith]
      · have h1 := congrFun e 1
        simp at h1
        simp [← h1, show a = 1 by linarith]
    · rintro (rfl | rfl)
      exacts [⟨right_mem_segment ℝ _ _, Or.inl (left_mem_segment ℝ _ _)⟩,
        ⟨left_mem_segment ℝ _ _, Or.inr (right_mem_segment ℝ _ _)⟩]
  · rw [hends]
    intro x hx
    let w : Finset (Fin 3 → ℝ) := {Pi.single 0 1, Pi.single 1 1}
    have hx' : x ∈ w := by rcases hx with rfl | rfl <;> simp [w]
    have hw : w ∈ (edgeComplex _ _ hne).faces := ⟨⟨_, hx'⟩, subset_rfl⟩
    have hxf : ({x} : Finset (Fin 3 → ℝ)) ∈ (edgeComplex _ _ hne).faces :=
      ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.2 hx'⟩
    refine mem_space_iff.2 ⟨{x}, ⟨hxf, {x}, hxf, subset_rfl, rfl, w, ⟨hw,
      Finset.singleton_subset_iff.2 hx', Finset.card_pair hne⟩, fun v hv => ?_⟩, by simp⟩
    exact Finset.eq_of_subset_of_card_le hv.1.2 (by rw [hv.2.2, Finset.card_pair hne])

/-! ### An annulus -/

section Annulus

open SpineModels PreAbstractSimplicialComplex

/-- A set of vertices lies in one of the lists. -/
abbrev LiesIn (Q : List (List ℕ)) (a : Finset (Fin 8)) : Prop :=
  ∃ q ∈ Q, ∀ i ∈ a, (i : ℕ) ∈ q

/-- The complex of the faces of some simplices with vertices below `8`. -/
def band (Q : List (List ℕ)) : PreAbstractSimplicialComplex (Fin 8) where
  faces := {a | a.Nonempty ∧ LiesIn Q a}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => ⟨h.1, fun i hi => h.2 i (hts hi)⟩⟩⟩

/-- The points of a complex have the weights of a convex combination over one of its faces. -/
theorem mem_space_band {Q : List (List ℕ)} {x : Fin 8 → ℝ} : x ∈ (realise (band Q)).space ↔
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ (Finset.univ.filter fun i => x i ≠ 0).Nonempty ∧
      LiesIn Q (Finset.univ.filter fun i => x i ≠ 0) :=
  mem_space_realise_iff

theorem nonempty_support {x : Fin 8 → ℝ} (h : ∑ i, x i = 1) :
    (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  exact ⟨i, by simpa using hi⟩

theorem space_band_append (Q R : List (List ℕ)) : (realise (band (Q ++ R))).space =
    (realise (band Q)).space ∪ (realise (band R)).space := by
  ext x
  simp only [mem_union, mem_space_band, LiesIn, List.mem_append, or_and_right, exists_or,
    ← and_or_left]

/-- The two triangles with the vertices `s`, `s + 1`, `s + 2` and `s + 3`. -/
def quad (s : Fin 8) : List (List ℕ) :=
  [[s, s + 1, s + 2].map Fin.val, [s + 1, s + 2, s + 3].map Fin.val]

/-- Two opposite edges of these triangles. -/
def rungs (s : Fin 8) : List (List ℕ) :=
  [[s, s + 1].map Fin.val, [s + 2, s + 3].map Fin.val]

/-- The coordinate of a point of the square that is not affine. -/
noncomputable def bend (p : Fin 2 → ℝ) : ℝ :=
  max ((p 0 + p 1) / 2) 0

/-- The square onto the two triangles with the vertices `s`, `s + 1`, `s + 2` and `s + 3`. -/
noncomputable def quadMap (s : Fin 8) (p : Fin 2 → ℝ) (i : Fin 8) : ℝ :=
  (![bend p - (p 0 + p 1) / 2, (1 + p 1) / 2 - bend p, (1 + p 0) / 2 - bend p, bend p, 0, 0, 0, 0] :
    Fin 8 → ℝ) (i - s)

theorem quadMap_add (s : Fin 8) (p : Fin 2 → ℝ) (i : Fin 8) : quadMap s p (i + s) =
    (![bend p - (p 0 + p 1) / 2, (1 + p 1) / 2 - bend p, (1 + p 0) / 2 - bend p, bend p, 0, 0, 0,
      0] : Fin 8 → ℝ) i := by
  rw [quadMap, add_sub_cancel_right]

theorem isPLEmbeddingOn_quadMap (s : Fin 8) :
    IsPLEmbeddingOn (Icc (-1 : Fin 2 → ℝ) 1) (quadMap s) := by
  classical
  let x : Fin 2 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    (LinearMap.proj i : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  let c : ℝ → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := fun r => AffineMap.const ℝ _ r
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc (-1 : Fin 2 → ℝ) 1 (L := {x 0 + x 1})
    (finite_singleton _)
  refine isPLEmbeddingOn_of_cells T hT hsp (fun p _ q _ h => ?_) fun σ hσ => ?_
  · have hw := fun i => (quadMap_add s p i).symm.trans ((congrFun h (i + s)).trans
      (quadMap_add s q i))
    have h1 := hw 1
    have h2 := hw 2
    have h3 := hw 3
    simp only [Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    ext i
    fin_cases i <;> simp <;> linarith
  · obtain ⟨b, hb⟩ : ∃ b : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ,
        ∀ p ∈ convexHull ℝ (σ : Set (Fin 2 → ℝ)), bend p = b p := by
      rcases hsign σ hσ _ rfl with h | h
      · refine ⟨(1 / 2 : ℝ) • (x 0 + x 1), fun p hp => ?_⟩
        have := h p hp
        simp [x] at this
        rw [bend, max_eq_left (by linarith)]
        simp [x]; ring
      · refine ⟨0, fun p hp => ?_⟩
        have := h p hp
        simp [x] at this
        rw [bend, max_eq_right (by linarith)]
        simp
    refine ⟨AffineMap.pi fun i => (![b - (1 / 2 : ℝ) • (x 0 + x 1), (1 / 2 : ℝ) • (c 1 + x 1) - b,
      (1 / 2 : ℝ) • (c 1 + x 0) - b, b, 0, 0, 0, 0] : Fin 8 → _) (i - s), fun p hp => ?_⟩
    ext i
    obtain ⟨i, rfl⟩ : ∃ j, j + s = i := ⟨i - s, sub_add_cancel i s⟩
    rw [quadMap_add, hb p hp]
    simp only [AffineMap.pi_apply, add_sub_cancel_right]
    fin_cases i <;> simp [x, c] <;> ring

theorem sum_quadMap (s : Fin 8) (p : Fin 2 → ℝ) : ∑ i, quadMap s p i = 1 := by
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  simp only [Equiv.coe_addRight, quadMap_add]
  simp [Fin.sum_univ_eight]
  ring

theorem mem_quad_iff {s : Fin 8} {x : Fin 8 → ℝ} :
    LiesIn (quad s) (Finset.univ.filter fun i => x i ≠ 0) ↔
      (x (0 + s) = 0 ∨ x (3 + s) = 0) ∧ ∀ i, 4 ≤ i → x (i + s) = 0 := by
  have key : ∀ s i : Fin 8, (((i + s : Fin 8) : ℕ) ∈ [s, s + 1, s + 2].map Fin.val ↔ i < 3) ∧
      (((i + s : Fin 8) : ℕ) ∈ [s + 1, s + 2, s + 3].map Fin.val ↔ i ≠ 0 ∧ i < 4) := by
    decide
  have shift : ∀ P : Fin 8 → Prop, (∀ i, P i) ↔ ∀ i, P (i + s) := fun P =>
    ((Equiv.addRight s).forall_congr_right (q := P)).symm
  simp only [LiesIn, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [quad, List.exists_mem_cons_iff, List.exists_mem_cons_iff,
    shift fun i => x i ≠ 0 → (i : ℕ) ∈ [s, s + 1, s + 2].map Fin.val,
    shift fun i => x i ≠ 0 → (i : ℕ) ∈ [s + 1, s + 2, s + 3].map Fin.val]
  simp only [(key s _).1, (key s _).2, List.not_mem_nil, false_and, exists_false, or_false]
  constructor
  · rintro (h | h)
    · exact ⟨.inr (by_contra fun h3 => absurd (h 3 h3) (by decide)), fun i hi =>
        by_contra fun h' => absurd (h i h') (not_lt.2 (le_trans (by decide) hi))⟩
    · exact ⟨.inl (by_contra fun h3 => absurd (h 0 h3).1 (by decide)), fun i hi =>
        by_contra fun h' => absurd (h i h').2 (not_lt.2 hi)⟩
  · rintro ⟨h | h, h4⟩
    · refine .inr fun i hi => ⟨fun e => hi (e ▸ h), ?_⟩
      by_contra hn
      exact hi (h4 i (not_lt.1 hn))
    · refine .inl fun i hi => ?_
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with e | e
      · exact hi (e ▸ h)
      · exact hi (h4 i e)

theorem image_quadMap (s : Fin 8) :
    quadMap s '' Icc (-1) 1 = (realise (band (quad s))).space := by
  ext y
  rw [mem_space_band, mem_quad_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have a0 : -1 ≤ p 0 := hp.1 0
    have a1 : -1 ≤ p 1 := hp.1 1
    have b0 : p 0 ≤ 1 := hp.2 0
    have b1 : p 1 ≤ 1 := hp.2 1
    refine ⟨fun i => ?_, sum_quadMap s p, nonempty_support (sum_quadMap s p), ?_, fun i hi => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ j, j + s = i := ⟨i - s, sub_add_cancel i s⟩
      rw [quadMap_add]
      rcases max_cases ((p 0 + p 1) / 2) 0 with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [bend, e] <;>
        fin_cases i <;> simp <;> linarith
    · simp only [quadMap_add, Matrix.cons_val_zero, Matrix.cons_val, bend]
      rcases max_cases ((p 0 + p 1) / 2) 0 with ⟨e, h⟩ | ⟨e, h⟩
      exacts [.inl (by rw [e, sub_self]), .inr e]
    · rw [quadMap_add]
      fin_cases i <;> first | rfl | exact absurd hi (by decide)
  · rintro ⟨h0, h1, -, h, h4⟩
    rw [← Equiv.sum_comp (Equiv.addRight s), Fin.sum_univ_eight] at h1
    simp only [Equiv.coe_addRight, h4 4 le_rfl, h4 5 (by decide), h4 6 (by decide),
      h4 7 (by decide), add_zero] at h1
    have e : bend ![2 * (y (2 + s) + y (3 + s)) - 1, 2 * (y (1 + s) + y (3 + s)) - 1] =
        y (3 + s) := by
      have := h0 (0 + s)
      have := h0 (3 + s)
      simp only [bend, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases h with h | h
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; exact h.symm
    refine ⟨![2 * (y (2 + s) + y (3 + s)) - 1, 2 * (y (1 + s) + y (3 + s)) - 1], ?_, ?_⟩
    · have := h0 (0 + s); have := h0 (1 + s); have := h0 (2 + s); have := h0 (3 + s)
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
    · ext i
      obtain ⟨i, rfl⟩ : ∃ j, j + s = i := ⟨i - s, sub_add_cancel i s⟩
      rw [quadMap_add, e]
      rw [zero_add] at h1
      fin_cases i <;> simp [h4]
      linarith

theorem mem_rungs_iff {s : Fin 8} {x : Fin 8 → ℝ} :
    LiesIn (rungs s) (Finset.univ.filter fun i => x i ≠ 0) ↔ (x (2 + s) = 0 ∧ x (3 + s) = 0 ∨
      x (0 + s) = 0 ∧ x (1 + s) = 0) ∧ ∀ i, 4 ≤ i → x (i + s) = 0 := by
  have key : ∀ s i : Fin 8, (((i + s : Fin 8) : ℕ) ∈ [s, s + 1].map Fin.val ↔ i < 2) ∧
      (((i + s : Fin 8) : ℕ) ∈ [s + 2, s + 3].map Fin.val ↔ i = 2 ∨ i = 3) := by
    decide
  have shift : ∀ P : Fin 8 → Prop, (∀ i, P i) ↔ ∀ i, P (i + s) := fun P =>
    ((Equiv.addRight s).forall_congr_right (q := P)).symm
  simp only [LiesIn, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [rungs, List.exists_mem_cons_iff, List.exists_mem_cons_iff,
    shift fun i => x i ≠ 0 → (i : ℕ) ∈ [s, s + 1].map Fin.val,
    shift fun i => x i ≠ 0 → (i : ℕ) ∈ [s + 2, s + 3].map Fin.val]
  simp only [(key s _).1, (key s _).2, List.not_mem_nil, false_and, exists_false, or_false]
  constructor
  · rintro (h | h)
    · exact ⟨.inl ⟨by_contra fun h' => absurd (h 2 h') (by decide),
        by_contra fun h' => absurd (h 3 h') (by decide)⟩, fun i hi =>
          by_contra fun h' => absurd (h i h') (not_lt.2 (le_trans (by decide) hi))⟩
    · refine ⟨.inr ⟨by_contra fun h' => absurd (h 0 h') (by decide),
        by_contra fun h' => absurd (h 1 h') (by decide)⟩, fun i hi => by_contra fun h' => ?_⟩
      rcases h i h' with rfl | rfl <;> exact absurd hi (by decide)
  · rintro ⟨⟨h2, h3⟩ | ⟨h0, h1⟩, h4⟩
    · refine .inl fun i hi => lt_of_not_ge fun hn => hi ?_
      rcases (show i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl | rfl | h
      exacts [h2, h3, h4 i h]
    · refine .inr fun i hi => ?_
      rcases (show i = 0 ∨ i = 1 ∨ (i = 2 ∨ i = 3) ∨ 4 ≤ i by omega) with rfl | rfl | h | h
      exacts [absurd h0 hi, absurd h1 hi, h, absurd (h4 i h) hi]

theorem image_attachingRegion (s : Fin 8) :
    quadMap s '' attachingRegion 2 1 = (realise (band (rungs s))).space := by
  have key : ∀ p ∈ Icc (-1 : Fin 2 → ℝ) 1, p ∈ attachingRegion 2 1 ↔
      quadMap s p (2 + s) = 0 ∧ quadMap s p (3 + s) = 0 ∨
        quadMap s p (0 + s) = 0 ∧ quadMap s p (1 + s) = 0 := fun p hp => by
    have a0 : -1 ≤ p 0 := hp.1 0
    have a1 : -1 ≤ p 1 := hp.1 1
    have b0 : p 0 ≤ 1 := hp.2 0
    have b1 : p 1 ≤ 1 := hp.2 1
    have h : p ∈ attachingRegion 2 1 ↔ p 0 = 1 ∨ p 0 = -1 := by
      show (p ∈ Icc (-1) 1 ∧ _) ↔ _
      rw [and_iff_right hp]
      simp [abs_eq]
    rw [h]
    simp only [quadMap_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, bend]
    rcases max_cases ((p 0 + p 1) / 2) 0 with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
    · constructor
      · rintro (h' | h')
        exacts [.inr ⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩]
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        exacts [.inr (by linarith), .inl (by linarith)]
    · constructor
      · rintro (h' | h')
        exacts [.inr ⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩]
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        exacts [.inr (by linarith), .inl (by linarith)]
  ext y
  rw [mem_space_band, mem_rungs_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h0, h1, hne, h⟩ := mem_space_band.1 ((image_quadMap s).subset ⟨p, hp.1, rfl⟩)
    exact ⟨h0, h1, hne, (key p hp.1).1 hp, (mem_quad_iff.1 h).2⟩
  · rintro ⟨h0, h1, hne, h, h4⟩
    obtain ⟨p, hp, rfl⟩ := (image_quadMap s).superset (mem_space_band.2 ⟨h0, h1, hne, mem_quad_iff.2
      ⟨h.symm.imp And.left And.right, h4⟩⟩)
    exact ⟨p, (key p hp).2 h, rfl⟩

/-- A square that is glued to a band along two opposite edges is a `1`-handle. -/
theorem isHandleStep_one {Q : List (List ℕ)} (s : Fin 8)
    (h : ∀ a : Finset (Fin 8), a.Nonempty →
      (LiesIn Q a ∧ LiesIn (quad s) a ↔ LiesIn (rungs s) a))
    (h' : ∀ w : Finset (Fin 8),
      (LiesIn Q w ∧ {s, s + 1} ⊆ w ∧ w.card = 3 ↔ w = {s - 1, s, s + 1}) ∧
        (LiesIn Q w ∧ {s + 2, s + 3} ⊆ w ∧ w.card = 3 ↔ w = {s + 2, s + 3, s + 4})) :
    IsHandleStep 2 1 (realise (band Q)) (realise (band (Q ++ quad s))) := by
  refine ⟨one_le_two, quadMap s, isPLEmbeddingOn_quadMap s, ?_, ?_, ?_⟩
  · rw [image_quadMap, space_band_append]
  · rw [image_quadMap, image_attachingRegion]
    ext x
    rw [mem_inter_iff, mem_space_band, mem_space_band, mem_space_band]
    constructor
    · rintro ⟨⟨h0, h1, hx, hQ⟩, -, -, -, hs⟩
      exact ⟨h0, h1, hx, (h _ hx).1 ⟨hQ, hs⟩⟩
    · rintro ⟨h0, h1, hx, hs⟩
      exact ⟨⟨h0, h1, hx, ((h _ hx).2 hs).1⟩, h0, h1, hx, ((h _ hx).2 hs).2⟩
  · rw [image_attachingRegion, boundary_realise]
    intro x hx
    obtain ⟨h0, h1, hx, hs⟩ := mem_space_band.1 hx
    obtain ⟨u, w, hau, hu, hw⟩ : ∃ u w : Finset (Fin 8), (Finset.univ.filter fun i => x i ≠ 0) ⊆ u ∧
        u.card = 2 ∧ ∀ w', LiesIn Q w' ∧ u ⊆ w' ∧ w'.card = 3 ↔ w' = w := by
      have hc : ∀ s : Fin 8, ({s, s + 1} : Finset (Fin 8)).card = 2 ∧
          ({s + 2, s + 3} : Finset (Fin 8)).card = 2 := by decide
      obtain ⟨q, hq, hxq⟩ := hs
      rcases List.mem_pair.1 hq with rfl | rfl
      · exact ⟨_, _, fun i hi => by simpa [Fin.ext_iff] using hxq i hi, (hc s).1, fun w => (h' w).1⟩
      · exact ⟨_, _, fun i hi => by simpa [Fin.ext_iff] using hxq i hi, (hc s).2, fun w => (h' w).2⟩
    obtain ⟨⟨q, hq, hwq⟩, huw, h3⟩ := (hw w).2 rfl
    refine mem_space_realise_iff.2 ⟨h0, h1, ⟨hx, ((h _ hx).2 hs).1⟩, u, ⟨hx.mono hau, q, hq,
      fun i hi => hwq i (huw hi)⟩, hau, hu, w, ⟨⟨?_, q, hq, hwq⟩, huw, h3⟩, fun w' hw' =>
        (hw w').1 ⟨hw'.1.2, hw'.2⟩⟩
    exact (hx.mono hau).mono huw

/-- A square that does not meet a band is a `0`-handle. -/
theorem isHandleStep_zero {Q : List (List ℕ)} (s : Fin 8)
    (h : ∀ a : Finset (Fin 8), a.Nonempty → LiesIn Q a → ¬LiesIn (quad s) a) :
    IsHandleStep 2 0 (realise (band Q)) (realise (band (Q ++ quad s))) := by
  refine ⟨zero_le_two, quadMap s, isPLEmbeddingOn_quadMap s, ?_, ?_, by simp [attachingRegion_zero]⟩
  · rw [image_quadMap, space_band_append]
  · rw [image_quadMap, attachingRegion_zero, image_empty]
    refine eq_empty_of_forall_notMem fun x ⟨hx, hx'⟩ => ?_
    obtain ⟨-, -, hne, hQ⟩ := mem_space_band.1 hx
    exact h _ hne hQ (mem_space_band.1 hx').2.2.2

/-- Bands are surfaces with boundary if the links of their vertices are arcs. -/
theorem isCombinatorialManifold_band {Q : List (List ℕ)} (hQ : ∀ q ∈ Q, ∀ m ∈ q, m < 8)
    (h : ∀ v < 8, linkAt v (Q.map fun q => join (q.map (2 ^ ·))) = [] ∨
      isStandard 1 (reduce (linkAt v (Q.map fun q => join (q.map (2 ^ ·)))))) :
    (realise (band Q)).IsCombinatorialManifoldWithBoundary 2 :=
  isCombinatorialManifoldWithBoundary_realise (Equiv.refl _) (fun _ => Iff.rfl) hQ h

/-- **An annulus** is two `0`-handles that are joined by two `1`-handles. -/
theorem hasHandleDecomposition_annulus : HasHandleDecomposition
    (realise (band ([] ++ quad 0 ++ quad 4 ++ quad 2 ++ quad 6))) 2 {0, 1} := by
  refine ⟨4, ![realise (band []), realise (band ([] ++ quad 0)),
    realise (band ([] ++ quad 0 ++ quad 4)), realise (band ([] ++ quad 0 ++ quad 4 ++ quad 2)),
    realise (band ([] ++ quad 0 ++ quad 4 ++ quad 2 ++ quad 6))], ?_, rfl, fun j => ?_,
    fun j => ?_⟩
  · exact eq_empty_of_forall_notMem fun x hx => by simp [mem_space_band, LiesIn] at hx
  · fin_cases j <;> exact isCombinatorialManifold_band (by decide) (by decide +kernel)
  · fin_cases j
    · exact ⟨0, .inl rfl, isHandleStep_zero 0 (by decide +kernel)⟩
    · exact ⟨0, .inl rfl, isHandleStep_zero 4 (by decide +kernel)⟩
    · exact ⟨1, .inr rfl, isHandleStep_one 2 (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, .inr rfl, isHandleStep_one 6 (by decide +kernel) (by decide +kernel)⟩

end Annulus

end HandleDecompositionSanity
