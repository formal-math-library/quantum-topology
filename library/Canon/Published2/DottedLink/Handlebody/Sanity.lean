/-
Tests for the open handlebodies of links with dots.
-/
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace
import Canon.Lemmas.Links2.DottedLink.OpenHandlebody
import Canon.Published2.DottedLink.Handlebody

/-!
# Tests for `IsOpenHandlebody` and `IsHandlebodyEmbedding`

Every framed link with dotted components has a handlebody: the compact 2-handlebody of the
components without a dot contains its interior. The maps of the ball and of the handles determine
the framings and the orientation, and the framings of the dotted components play no part.
-/

namespace Published2.DottedLink.HandlebodyTests

open Metric Set Topology
open scoped Manifold ContDiff

variable {n : ℕ} {r : ℝ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {d : Set (Fin n)} {Δ : Fin n → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-! ### The pieces of the interior -/

section Pieces

variable {T : Knot.Tube K} {X : Type} [TopologicalSpace X] {g : EuclideanSpace ℝ (Fin 4) → X}
  {η : Fin n → ℂ × ℂ → X}

/-- The dotted ball is an open part of the handlebody, every handle of a component without a dot is
embedded without its outer boundary, and it is glued to the ball along the solid torus of the
tube. -/
theorem isOpenEmbedding_and_gluing (h : IsOpenHandlebody r T d Δ g η) :
    IsOpenEmbedding (fun p : dottedBall r d Δ => g p) ∧
      ∀ i ∉ d, InjOn (η i) (closedBall 0 1 ×ˢ ball 0 1) ∧ ∀ (t : ℝ) (b : ℂ), ‖b‖ < 1 →
        η i (Complex.exp (t * Complex.I), b) = g (T i (t, b)) :=
  ⟨h.isOpenEmbedding, fun _ hi => ⟨h.injOn hi, fun t _ hb => h.gluing hi t hb⟩⟩

/-- The handles are disjoint from each other and from the dotted ball. -/
theorem disjoint_pieces (h : IsOpenHandlebody r T d Δ g η) {i : Fin n} (hi : i ∉ d) :
    Disjoint (η i '' (closedBall 0 1 ×ˢ ball 0 1)) (g '' dottedBall r d Δ) ∧
      ∀ j ∉ d, i ≠ j →
        Disjoint (η i '' (closedBall 0 1 ×ˢ ball 0 1)) (η j '' (closedBall 0 1 ×ˢ ball 0 1)) := by
  obtain ⟨⟨hr, hr1⟩, h, m, f, φ, hf, hφ, hg, hη⟩ := h
  obtain ⟨j, rfl⟩ : i ∈ range f := hf ▸ hi
  refine ⟨disjoint_left.2 ?_, fun i' hi' hne => disjoint_left.2 ?_⟩
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ ⟨p, hp, he⟩
    have h1 := hη j (⟨a, ha⟩, ⟨b, ball_subset_closedBall hb⟩) ⟨_, handle_mem_openHandlebody T f
      f.injective hr hr1 h hi (mem_ball_zero_iff.1 hb)⟩ rfl
    have h2 := hg ⟨p, ball_subset_closedBall hp.1⟩ ⟨_, ball_mem_openHandlebody T f f.injective
      (p := ⟨p, ball_subset_closedBall hp.1⟩) hp⟩ rfl
    have h3 := congrArg Subtype.val (hφ.injective (h2.symm.trans (he.trans h1)))
    obtain ⟨c, -, hc⟩ := eq_tube_of_ball_eq_handle T f h3
    have hp1 := mem_ball_zero_iff.1 hp.1
    have hc : p = _ := hc
    exact (hc ▸ hp1).ne (norm_eq_of_mem_sphere _)
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ ⟨⟨a', b'⟩, ⟨ha', hb'⟩, he⟩
    obtain ⟨j', rfl⟩ : i' ∈ range f := hf ▸ hi'
    have h1 := hη j (⟨a, ha⟩, ⟨b, ball_subset_closedBall hb⟩) ⟨_, handle_mem_openHandlebody T f
      f.injective hr hr1 h hi (mem_ball_zero_iff.1 hb)⟩ rfl
    have h2 := hη j' (⟨a', ha'⟩, ⟨b', ball_subset_closedBall hb'⟩) ⟨_, handle_mem_openHandlebody T f
      f.injective hr hr1 h hi' (mem_ball_zero_iff.1 hb')⟩ rfl
    have h3 := congrArg Subtype.val (hφ.injective (h1.symm.trans (he.symm.trans h2)))
    exact hne (congrArg f (eq_of_handle_eq_handle T f f.injective h3).1)

/-- No constant map of the ball exhibits a handlebody. -/
theorem not_isOpenHandlebody_const (x : X) : ¬ IsOpenHandlebody r T d Δ (fun _ => x) η := by
  intro h
  have hr := h.1
  have h0 := zero_mem_dottedBall (d := d) (Δ := Δ) hr.1 hr.2.le
  have h1 : EuclideanSpace.single 0 (r / 2) ∈ dottedBall r d Δ :=
    ball_subset_dottedBall hr.2.le (mem_ball_zero_iff.2 (by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
      linarith))
  have h2 := congrArg Subtype.val (h.isOpenEmbedding.injective
    (a₁ := ⟨0, h0⟩) (a₂ := ⟨EuclideanSpace.single 0 (r / 2), h1⟩) rfl)
  have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h2
  simp at h3
  linarith

end Pieces

/-! ### Handlebodies in the ball and in compact 2-handlebodies -/

/-- **Example.** If all components carry a dot, the handlebody is the dotted ball in `ℝ⁴`. -/
theorem isHandlebodyEmbedding_id {a : Fin n → ℤ} (hr : 0 < r) (hr1 : r < 1)
    (h : IsSpanningDiscs K univ Δ) (η : Fin n → ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    IsHandlebodyEmbedding r ⟨K, a⟩ univ Δ (Manifold.Orientation.euclidean 4)
      (fun p : EuclideanSpace ℝ (Fin 4) => p) η := by
  obtain ⟨T, -⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq K a
  refine ⟨T, fun i hi => absurd (mem_univ i) hi, isOpenHandlebody_univ T hr hr1 h η, fun p _ => ?_,
    fun i hi => absurd (mem_univ i) hi,
    fun p _ => Manifold.Orientation.preservesAt_id (Manifold.Orientation.euclidean 4) p⟩
  exact ⟨contMDiffWithinAt_id, _, hasMFDerivWithinAt_id _ _, Function.bijective_id⟩

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin n → ℂ × ℂ → W}

/-- The 2-handlebody of the components without a dot contains the interior of the handlebody. -/
theorem isHandlebodyEmbedding_of_isTwoHandlebodyData
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hr : 0 < r) (hr1 : r < 1) (hΔ : IsSpanningDiscs L.toLink d Δ) (T : Knot.Tube L.toLink)
    (hT : ∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) {m : ℕ}
    {f : Fin m ↪ Fin n} (hf : range f = dᶜ)
    {φ : Kirby.Trace (Kirby.attachingMap (T.sublink f)) ≃ₜ W}
    (h : Kirby.IsTwoHandlebodyData o (T.sublink f) φ g fun j => η (f j)) :
    IsHandlebodyEmbedding r L d Δ o g η := by
  refine ⟨T, hT, isOpenHandlebody_of_isTwoHandlebodyData hr hr1 hΔ hf h, fun p hp => ?_,
    fun i hi q hq => ?_, fun p hp => h.2.2.2.2 p hp.1⟩
  · refine h.2.2.1 p ⟨?_, fun hb => ?_⟩
    · rcases hp with hp | hp
      · exact ball_subset_closedBall hp.1
      · obtain ⟨i, -, x, -, rfl⟩ := mem_iUnion₂.1 hp
        exact sphere_subset_closedBall x.2
    · obtain ⟨j, x, ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hb
      rcases hp with hp | hp
      · exact (mem_ball_zero_iff.1 hp.1).ne (norm_eq_of_mem_sphere _)
      · obtain ⟨i, -, x, ⟨⟨s, b⟩, ⟨-, hb'⟩, rfl⟩, he⟩ := mem_iUnion₂.1 hp
        obtain ⟨-, rfl, -⟩ := T.injective (Subtype.ext he)
        exact (mem_ball_zero_iff.1 hb').ne (mem_sphere_zero_iff_norm.1 hw)
  · obtain ⟨j, rfl⟩ : i ∈ range f := hf ▸ hi
    exact h.2.2.2.1 j q ⟨⟨hq.1, ball_subset_closedBall hq.2⟩, fun hq' =>
      (mem_ball_zero_iff.1 hq.2).ne (mem_sphere_zero_iff_norm.1 hq'.2)⟩

/-- The maps determine the framings of the components without a dot. -/
theorem framing_eq {a b : Fin n → ℤ} (h : IsHandlebodyEmbedding r ⟨K, a⟩ d Δ o g η)
    (h' : IsHandlebodyEmbedding r ⟨K, b⟩ d Δ o g η) {i : Fin n} (hi : i ∉ d) : a i = b i := by
  obtain ⟨T, hT, h, -⟩ := h
  obtain ⟨T', hT', h', -⟩ := h'
  have key := tube_eq_of_gluing ((h.injOn hi).mono (prod_mono_left sphere_subset_closedBall))
    (fun t b hb => h.gluing hi t hb) fun t b hb => h'.gluing hi t hb
  refine (hT i hi).symm.trans (Eq.trans ?_ (hT' i hi))
  congr 1
  refine Knot.Link.ext fun j t => ?_
  fin_cases j
  · exact key t (by simp)
  · exact key t (by simp)

/-- The framings of the dotted components play no part. -/
theorem isHandlebodyEmbedding_congr {a b : Fin n → ℤ}
    (h : IsHandlebodyEmbedding r ⟨K, a⟩ d Δ o g η) (hab : ∀ i ∉ d, a i = b i) :
    IsHandlebodyEmbedding r ⟨K, b⟩ d Δ o g η :=
  let ⟨T, hT, h⟩ := h
  ⟨T, fun i hi => (hT i hi).trans (hab i hi), h⟩

/-- The maps determine the orientation: they do not exhibit the handlebody for the opposite one. -/
theorem not_isHandlebodyEmbedding_neg
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsHandlebodyEmbedding r L d Δ o g η) : ¬ IsHandlebodyEmbedding r L d Δ (-o) g η := by
  rintro ⟨-, -, -, -, -, h'⟩
  obtain ⟨T, -, ⟨hr, -⟩, -, -, h''⟩ := h
  have h0 := zero_mem_dottedBall (d := d) (Δ := Δ) hr.1 hr.2.le
  obtain ⟨A, hA, hA'⟩ := h' 0 h0
  obtain ⟨B, hB, hB'⟩ := h'' 0 h0
  have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  subst hAB
  exact Module.Ray.ne_neg_self _ (hB'.symm.trans hA')

end Compact

/-- **Example.** Every framed link with disjoint spanning discs of its dotted components has a
handlebody. If all components carry a dot it is the one above, and otherwise it lies in the
2-handlebody of the other components. -/
theorem exists_isHandlebodyEmbedding
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hΔ : IsSpanningDiscs L.toLink d Δ) (hd : d ≠ univ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) 1 W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W),
      IsHandlebodyEmbedding r L d Δ o g η := by
  obtain ⟨T, -, hT⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥dᶜ
  let f : Fin m ↪ Fin n := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : range f = dᶜ := (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_val
  have : NeZero m := ⟨fun hm => hd (by
    subst hm
    rw [← compl_compl d, ← hf, range_eq_empty, compl_empty])⟩
  obtain ⟨o, ho⟩ := Kirby.exists_orientation_roundedBall (T.sublink f)
  refine ⟨(Kirby.roundedGluing (T.sublink f)).Space, inferInstance, inferInstance,
    IsManifold.of_le (n := ∞) (by simp), o, Kirby.roundedBall (T.sublink f),
    Function.extend f (Kirby.roundedHandle (T.sublink f)) fun _ _ => Kirby.roundedBall _ 0,
    isHandlebodyEmbedding_of_isTwoHandlebodyData hr hr1 hΔ T (fun i _ => hT i) hf
      (φ := Kirby.roundedTraceHomeomorph (T.sublink f)) ?_⟩
  simp only [f.injective.extend_apply]
  refine ⟨fun p => rfl, fun i q => rfl, fun p hp =>
    Kirby.isLocalDiffeomorphWithinAt_roundedBall _ hp.1 hp.2, fun i q hq => ?_, ho⟩
  exact Kirby.isLocalDiffeomorphWithinAt_roundedHandle _ i hq.1 fun h => hq.2
    ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩

end Published2.DottedLink.HandlebodyTests
