/-
Tests for embedded pairs of pants.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Published3.Surface.EmbeddedPants

/-!
# Tests for embedded pairs of pants

* The projection of the plane to the torus embeds a small pair of pants.  It does not embed the
  pair of pants in the unit disc, on which it is not injective, and a small pair of pants is not
  embedded in the torus with the reversed orientation.
* An embedded pair of pants is a topological embedding of the closed pair of pants, its interior is
  open in the surface, and orientation preserving diffeomorphisms carry it to another one.
* A map that is smooth with invertible differential up to the boundary is an embedded pair of pants
  exactly when it is injective and preserves the orientation.
* The values outside the pair of pants do not matter.
-/

namespace Published3.EmbeddedPantsSanity

open Manifold Metric Set
open scoped Manifold ContDiff

/-- The disc of radius `4 r` about the origin without two discs of radius `r`. -/
noncomputable def pants (r : ℝ) (hr : 0 < r) : GoldmanTuraev.PlanarSurface 2 where
  centre := 0
  radius := 4 * r
  holeCentre := ![!₂[-2 * r, 0], !₂[2 * r, 0]]
  holeRadius _ := r
  baseAngle := 0
  radius_pos := by positivity
  holeRadius_pos _ := hr
  subset_ball i := by
    refine closedBall_subset_ball' ?_
    fin_cases i <;>
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos hr] <;>
      linarith
  disjoint i j h := by
    refine closedBall_disjoint_closedBall ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, Real.dist_eq, lt_abs]
        grind

/-- The points of the vertical axis at distance at most `4 r` from the origin are in the pair of
pants. -/
theorem mem_carrier {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : |s| ≤ 4 * r) :
    !₂[0, s] ∈ (pants r hr).carrier := by
  refine ⟨?_, ?_⟩
  · simpa [pants, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs] using hs
  · simp only [mem_iUnion, not_exists]
    intro i hi
    rw [mem_ball, EuclideanSpace.dist_eq] at hi
    replace hi := (Real.sqrt_lt' (show 0 < (pants r hr).holeRadius i from hr)).1 hi
    fin_cases i <;> simp [pants, Fin.sum_univ_two, Real.dist_eq, sq_abs] at hi <;>
      nlinarith [sq_nonneg s]

/-- The origin is in the interior of the pair of pants. -/
theorem zero_mem {r : ℝ} (hr : 0 < r) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (pants r hr).openPart := by
  refine ⟨mem_ball_self (pants r hr).radius_pos, ?_⟩
  simp only [mem_iUnion, not_exists]
  intro i
  fin_cases i <;> simp [pants, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs,
    abs_of_pos hr] <;> linarith

/-- The projection of the plane to the torus is injective on the points of norm less than one
half. -/
theorem eq_of_proj_eq {x y : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1 / 2) (hy : ‖y‖ < 1 / 2)
    (h : FlatTorus.proj x = FlatTorus.proj y) : x = y := by
  ext i
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h i
  have h1 := abs_lt.1 ((Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans_lt hx)
  have h2 := abs_lt.1 ((Real.norm_eq_abs (y i) ▸ PiLp.norm_apply_le y i).trans_lt hy)
  have h3 : |(n : ℝ)| < 1 := by rw [← hn, abs_lt]; constructor <;> linarith
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h4, Int.cast_zero, sub_eq_zero] at hn
  exact hn.symm

/-- The projection of the plane to the torus embeds a small pair of pants. -/
theorem torus : IsEmbeddedPants (pants (1 / 16) (by norm_num)) (FlatTorus.orientation 2)
    FlatTorus.proj := by
  have hb : ∀ z ∈ (pants (1 / 16) (by norm_num)).carrier, ‖z‖ < 1 / 2 := fun z hz => by
    have h1 := hz.1
    simp only [pants, mem_closedBall, dist_zero_right] at h1
    linarith
  exact ⟨FlatTorus.continuous_proj.continuousOn, fun x hx y hy => eq_of_proj_eq (hb x hx) (hb y hy),
    fun x _ => ⟨FlatTorus.isLocalDiffeomorph_proj ∞ x, FlatTorus.preserves_proj 2 x⟩⟩

/-- The projection to the torus does not embed the pair of pants in the disc of radius one half,
where it identifies opposite points of the outer circle. -/
theorem torus_not : ¬ IsEmbeddedPants (pants (1 / 8) (by norm_num)) (FlatTorus.orientation 2)
    FlatTorus.proj := by
  intro h
  have h1 := h.2.1 (mem_carrier (by norm_num) (s := 1 / 2) (by norm_num [abs_of_pos]))
    (mem_carrier (by norm_num) (s := -1 / 2) (by norm_num [abs_of_neg]))
    (FlatTorus.proj_eq_proj_iff.2 fun i => by
      fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨-1, by norm_num⟩)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  norm_num at h2

/-- A small pair of pants is not embedded when one point of the outer circle is sent elsewhere. -/
theorem torus_update_not :
    ¬ IsEmbeddedPants (pants (1 / 16) (by norm_num)) (FlatTorus.orientation 2)
      (Function.update FlatTorus.proj !₂[0, 1 / 4] (FlatTorus.proj !₂[0, 1 / 2])) := by
  intro h
  have hγ : Continuous fun s : ℝ => (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  have h1 := (h.1.comp hγ.continuousOn (s := Icc (-1 / 4) (1 / 4)) fun s hs =>
    mem_carrier (by norm_num) (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]))
    (1 / 4) ⟨by norm_num, le_rfl⟩
  have h2 := h1.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT (by norm_num)))
  have h3 := ((FlatTorus.continuous_proj.comp hγ).tendsto (1 / 4)).mono_left
    (nhdsWithin_le_nhds (s := Iio (1 / 4)))
  have h4 := tendsto_nhds_unique (h2.congr' ?_) h3
  · have h5 : FlatTorus.proj !₂[0, 1 / 2] = FlatTorus.proj !₂[0, 1 / 4] := by simpa using h4
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h5 1
    have h6 : -1 < n ∧ n < 0 := by
      constructor <;> rify <;> rw [← hn] <;> norm_num
    omega
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine Function.update_of_ne (fun h5 => (mem_Iio.1 hs).ne ?_) _ _
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h5

/-- The projection to the torus with the reversed orientation embeds no pair of pants. -/
theorem torus_neg_not :
    ¬ IsEmbeddedPants (pants (1 / 16) (by norm_num)) (-FlatTorus.orientation 2) FlatTorus.proj := by
  intro h
  exact (FlatTorus.preserves_proj 2 0).not_neg (h.2.2 0 (zero_mem _)).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {P : GoldmanTuraev.PlanarSurface 2} {o : Manifold.Orientation I M}
  {f : EuclideanSpace ℝ (Fin 2) → M}

/-- The interior of a pair of pants is a part of it. -/
theorem openPart_subset : (P.openPart : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P.carrier := fun _ hx =>
  ⟨ball_subset_closedBall hx.1, fun h => hx.2 (iUnion_mono (fun _ => ball_subset_closedBall) h)⟩

/-- An embedded pair of pants is a topological embedding of the closed pair of pants. -/
theorem isClosedEmbedding [T2Space M] (h : IsEmbeddedPants P o f) :
    Topology.IsClosedEmbedding (P.carrier.domRestrict f) := by
  have : CompactSpace P.carrier := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball))
  exact (continuousOn_iff_continuous_domRestrict.1 h.1).isClosedEmbedding
    (injOn_iff_injective.1 h.2.1)

/-- The interior of an embedded pair of pants is open in the surface. -/
theorem isOpen_image (h : IsEmbeddedPants P o f) : IsOpen (f '' P.openPart) :=
  isOpen_image_of_forall_isLocalDiffeomorphAt P.openPart.isOpen fun x hx => (h.2.2 x hx).1

/-- The points of a pair of pants are limits of points of its interior. -/
theorem carrier_subset_closure :
    P.carrier ⊆ closure (P.openPart : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  have hU : ∀ s : Set (Fin 2), IsOpen (⋃ i ∈ s, closedBall (P.holeCentre i) (P.holeRadius i))ᶜ :=
    fun s => (s.toFinite.isClosed_biUnion fun _ _ => isClosed_closedBall).isOpen_compl
  by_cases h : ∃ i, x ∈ closedBall (P.holeCentre i) (P.holeRadius i)
  · obtain ⟨i, hi⟩ := h
    have h1 : x ∈ closure (closedBall (P.holeCentre i) (P.holeRadius i))ᶜ := by
      rw [closure_compl, interior_closedBall _ (P.holeRadius_pos i).ne']
      exact fun h2 => hx.2 (mem_iUnion.2 ⟨i, h2⟩)
    have h2 : x ∈ (⋃ j ∈ ({i}ᶜ : Set (Fin 2)), closedBall (P.holeCentre j) (P.holeRadius j))ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun j hj h3 => Set.disjoint_left.1 (P.disjoint hj) h3 hi
    refine closure_mono ?_ (((isOpen_ball.inter (hU {i}ᶜ)).inter_closure
      ⟨⟨P.subset_ball i hi, h2⟩, h1⟩))
    rintro y ⟨⟨hy, hy1⟩, hy2⟩
    refine ⟨hy, fun h3 => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h3
    rcases eq_or_ne j i with rfl | hji
    · exact hy2 hj
    · exact hy1 (mem_biUnion hji hj)
  · push Not at h
    have h1 : x ∈ closure (ball P.centre P.radius) := by
      rw [closure_ball _ P.radius_pos.ne']
      exact hx.1
    refine closure_mono ?_ ((hU univ).inter_closure ⟨?_, h1⟩)
    · rintro y ⟨hy, hy1⟩
      exact ⟨hy1, fun h3 => hy (by simpa using h3)⟩
    · simpa using h

/-- The notion of the source: a map that is smooth with invertible differential on the whole pair of
pants, up to the boundary, is an embedded pair of pants exactly when it is injective and preserves
the orientation. -/
theorem iff_of_isLocalDiffeomorphAt
    (hf : ∀ x ∈ P.carrier, IsLocalDiffeomorphAt (𝓡 2) I ∞ f x) :
    IsEmbeddedPants P o f ↔ InjOn f P.carrier ∧
      ∀ x ∈ P.carrier, (Manifold.Orientation.euclidean 2).PreservesAt o f x := by
  refine ⟨fun h => ⟨h.2.1, fun x hx => ?_⟩, fun h => ⟨fun x hx => ?_, h.1, fun x hx =>
    ⟨hf x (openPart_subset hx), h.2 x (openPart_subset hx)⟩⟩⟩
  · exact Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
      (hf x hx) (closure_mono (fun y hy => (h.2.2 y hy).2) (carrier_subset_closure hx))
  · exact (hf x hx).contMDiffAt.continuousAt.continuousWithinAt

/-- The values outside the pair of pants do not matter. -/
theorem congr {g : EuclideanSpace ℝ (Fin 2) → M} (h : IsEmbeddedPants P o f)
    (hg : EqOn f g P.carrier) : IsEmbeddedPants P o g := by
  refine ⟨h.1.congr hg.symm, h.2.1.congr hg, fun x hx => ?_⟩
  have h1 : f =ᶠ[nhds x] g :=
    Filter.eventually_of_mem (P.openPart.isOpen.mem_nhds hx) fun y hy => hg (openPart_subset hy)
  exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq (h.2.2 x hx).1 h1,
    (h.2.2 x hx).2.congr_of_eventuallyEq h1⟩

/-- An orientation preserving diffeomorphism carries an embedded pair of pants to another one. -/
theorem comp {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    {o' : Manifold.Orientation I N} (h : IsEmbeddedPants P o f) (Φ : M ≃ₘ^∞⟮I, I⟯ N)
    (hΦ : o.Preserves o' Φ) : IsEmbeddedPants P o' (Φ ∘ f) := by
  refine ⟨Φ.continuous.comp_continuousOn h.1, Φ.injective.comp_injOn h.2.1, fun x hx =>
    ⟨IsLocalDiffeomorphAt.comp I N (h.2.2 x hx).1 (Φ.isLocalDiffeomorph _),
      (hΦ _).comp (h.2.2 x hx).2 (Φ.mdifferentiable (by simp) _)
        ((h.2.2 x hx).1.mdifferentiableAt (by simp))⟩⟩

end Published3.EmbeddedPantsSanity
