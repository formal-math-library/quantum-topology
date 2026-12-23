import Canon.Lemmas.Links3.Hyperbolic.KleinSegment
import Canon.Published3.Hyperbolic.ConvexHull
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology

/-!
# Tests for closed convex hulls in hyperbolic 3-space
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic _root_.Hyperbolic.UpperHalfSpace _root_.Hyperbolic.IsBorromeanStructure
  Published3.Links Set

/-- The hull contains the set. -/
theorem subset_closedConvexHull (S : Set UpperHalfSpace) : S ⊆ closedConvexHull S :=
  subset_sInter fun _ hC => hC.1

/-- The hull is closed. -/
theorem isClosed_closedConvexHull (S : Set UpperHalfSpace) : IsClosed (closedConvexHull S) :=
  isClosed_sInter fun _ hC => hC.2.1

/-- The hull contains the geodesic segment between two of its points. -/
theorem mem_closedConvexHull_of_dist_add_dist {S : Set UpperHalfSpace} {p q x : UpperHalfSpace}
    (hp : p ∈ closedConvexHull S) (hq : q ∈ closedConvexHull S)
    (hx : dist p x + dist x q = dist p q) : x ∈ closedConvexHull S :=
  mem_sInter.2 fun C hC => hC.2.2 p (hp C hC) q (hq C hC) x hx

/-- **The Klein model.**  A point lies in the closed convex hull of `S` exactly when its Klein
coordinates lie in the closure of the Euclidean convex hull of the Klein coordinates of `S`. -/
theorem mem_closedConvexHull_iff {S : Set UpperHalfSpace} {p : UpperHalfSpace} :
    p ∈ closedConvexHull S ↔ kleinCoord p ∈ closure (convexHull ℝ (kleinCoord '' S)) := by
  constructor
  · intro h
    refine h {x | kleinCoord x ∈ closure (convexHull ℝ (kleinCoord '' S))}
      ⟨fun x hx => subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hx)),
        isClosed_closure.preimage KleinSegment.continuous_kleinCoord, fun a ha b hb x hx => ?_⟩
    exact (convex_convexHull ℝ _).closure.segment_subset ha hb
      (KleinSegment.dist_add_dist_eq_iff.1 hx)
  · intro h C hC
    have hconv : Convex ℝ (kleinCoord '' C) := by
      refine convex_iff_segment_subset.2 ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ k hk
      obtain ⟨x, rfl⟩ := KleinSegment.exists_of_mem_segment hk
      exact ⟨x, hC.2.2 a ha b hb x (KleinSegment.dist_add_dist_eq_iff.2 hk), rfl⟩
    have hmem := closure_mono (convexHull_min (image_mono hC.1) hconv) h
    exact hC.2.1.closure_subset (KleinSegment.mem_closure_iff.2 hmem)

/-- For a finite set the closure is not needed. -/
theorem mem_closedConvexHull_iff_of_finite {S : Set UpperHalfSpace} (hS : S.Finite)
    {p : UpperHalfSpace} :
    p ∈ closedConvexHull S ↔ kleinCoord p ∈ convexHull ℝ (kleinCoord '' S) := by
  rw [mem_closedConvexHull_iff, ((hS.image _).isClosed_convexHull ℝ).closure_eq]

/-- The hull of the empty set is empty. -/
theorem closedConvexHull_empty : closedConvexHull ∅ = ∅ := by
  ext p
  simp [mem_closedConvexHull_iff]

/-- The hull of a point. -/
theorem closedConvexHull_singleton (p : UpperHalfSpace) : closedConvexHull {p} = {p} := by
  ext x
  rw [mem_closedConvexHull_iff_of_finite (finite_singleton p), image_singleton,
    convexHull_singleton, mem_singleton_iff, mem_singleton_iff, kleinCoord_injective.eq_iff]

/-- The hull of two points is the geodesic segment between them. -/
theorem closedConvexHull_pair (p q : UpperHalfSpace) :
    closedConvexHull {p, q} = {x | dist p x + dist x q = dist p q} := by
  ext x
  rw [mem_closedConvexHull_iff_of_finite (toFinite _), image_pair, convexHull_pair]
  exact KleinSegment.dist_add_dist_eq_iff.symm

/-- **Triangles.**  The hull of three points consists of the geodesic segments from the first to
the points of the opposite side. -/
theorem closedConvexHull_triple (p q r : UpperHalfSpace) :
    closedConvexHull {p, q, r} = {x | ∃ y, dist q y + dist y r = dist q r ∧
      dist p x + dist x y = dist p y} := by
  ext x
  rw [mem_closedConvexHull_iff_of_finite (toFinite _), image_insert_eq, image_pair,
    convexHull_insert (insert_nonempty _ _), convexHull_pair, mem_convexJoin]
  simp only [mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, hx⟩
    obtain ⟨y, rfl⟩ := KleinSegment.exists_of_mem_segment hk
    exact ⟨y, KleinSegment.dist_add_dist_eq_iff.2 hk, KleinSegment.dist_add_dist_eq_iff.2 hx⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨_, KleinSegment.dist_add_dist_eq_iff.1 hy, KleinSegment.dist_add_dist_eq_iff.1 hx⟩

/-- Isometries carry hulls to hulls. -/
theorem closedConvexHull_image (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (S : Set UpperHalfSpace) :
    closedConvexHull (f '' S) = f '' closedConvexHull S := by
  have key : ∀ (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (T : Set UpperHalfSpace),
      closedConvexHull (g '' T) ⊆ g '' closedConvexHull T := fun g T =>
    sInter_subset_of_mem ⟨image_mono (subset_closedConvexHull T),
      g.toHomeomorph.isClosedMap _ (isClosed_closedConvexHull T), by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ x hx
        refine ⟨g.symm x, mem_closedConvexHull_of_dist_add_dist ha hb ?_, g.apply_symm_apply x⟩
        rw [← g.dist_eq a, ← g.dist_eq _ b, ← g.dist_eq a b, g.apply_symm_apply, hx]⟩
  refine (key f S).antisymm ?_
  rintro _ ⟨x, hx, rfl⟩
  have h := key f.symm (f '' S)
  rw [image_image] at h
  simp only [f.symm_apply_apply, image_id'] at h
  obtain ⟨y, hy, rfl⟩ := h hx
  rwa [f.apply_symm_apply]

/-- The hull of an open half-space is the closed half-space. -/
theorem closedConvexHull_re_neg :
    closedConvexHull {p | p.z.re < 0} = {p | p.z.re ≤ 0} := by
  refine Subset.antisymm (sInter_subset_of_mem ⟨fun p (hp : p.z.re < 0) => hp.le, isClosed_le
    (Complex.continuous_re.comp continuous_fst_coord) continuous_const,
    fun p hp q hq x => re_le_of_dist_add_eq hp hq⟩) fun p hp => ?_
  refine (isClosed_closedConvexHull _).closure_subset_iff.2 (subset_closedConvexHull _) ?_
  rcases (show p.z.re ≤ 0 from hp).lt_or_eq with h | h
  · exact subset_closure h
  · exact frontier_subset_closure ((frontier_re_lt 0).symm ▸ h)

/-- The hull of a horosphere is the horoball. -/
theorem closedConvexHull_horosphere : closedConvexHull {p | p.t = 1} = {p | 1 ≤ p.t} := by
  refine Subset.antisymm (sInter_subset_of_mem ⟨fun p hp => ge_of_eq hp, isClosed_le
    continuous_const continuous_snd_coord, fun p hp q hq x => one_le_t_of_dist_add_eq hp hq⟩)
    fun p hp => ?_
  have hp : 1 ≤ p.t := hp
  set r := √(p.t ^ 2 - 1) with hr
  have hr2 : r ^ 2 = p.t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hmem : ∀ z : ℂ, UpperHalfSpace.mk z 1 one_pos ∈ closedConvexHull {p | p.t = 1} :=
    fun z => subset_closedConvexHull _ rfl
  refine mem_closedConvexHull_of_dist_add_dist (hmem (p.z - r)) (hmem (p.z + r))
    (KleinSegment.dist_add_dist_eq_iff.2 ?_)
  have hN := normSq_add_sq_pos p
  have ha := Complex.normSq_nonneg (p.z - r)
  have hb := Complex.normSq_nonneg (p.z + r)
  have ea : Complex.normSq (p.z - r) = Complex.normSq p.z - 2 * r * p.z.re + r ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have eb : Complex.normSq (p.z + r) = Complex.normSq p.z + 2 * r * p.z.re + r ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  refine ⟨(Complex.normSq (p.z - r) + 2) / (2 * (Complex.normSq p.z + p.t ^ 2 + 1)),
    (Complex.normSq (p.z + r) + 2) / (2 * (Complex.normSq p.z + p.t ^ 2 + 1)),
    by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq (by positivity), ea, eb, hr2]
    ring
  · have key : ∀ (N A B u v w : ℝ), N ≠ 0 → A ≠ 0 → B ≠ 0 → u + v = 2 * w →
        A / (2 * N) * (u / A) + B / (2 * N) * (v / B) = w / N := by
      intro N A B u v w hN hA hB h
      field_simp
      linarith
    have hA : Complex.normSq (p.z - r) + 1 ^ 2 + 1 = Complex.normSq (p.z - r) + 2 := by ring
    have hB : Complex.normSq (p.z + r) + 1 ^ 2 + 1 = Complex.normSq (p.z + r) + 2 := by ring
    funext j
    fin_cases j
    · change _ * (2 * (p.z - r).re / (Complex.normSq (p.z - r) + 1 ^ 2 + 1)) +
        _ * (2 * (p.z + r).re / (Complex.normSq (p.z + r) + 1 ^ 2 + 1)) =
        2 * p.z.re / (Complex.normSq p.z + p.t ^ 2 + 1)
      rw [hA, hB]
      refine key _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) ?_
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      ring
    · change _ * (2 * (p.z - r).im / (Complex.normSq (p.z - r) + 1 ^ 2 + 1)) +
        _ * (2 * (p.z + r).im / (Complex.normSq (p.z + r) + 1 ^ 2 + 1)) =
        2 * p.z.im / (Complex.normSq p.z + p.t ^ 2 + 1)
      rw [hA, hB]
      refine key _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) ?_
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im]
      ring
    · change _ * ((Complex.normSq (p.z - r) + 1 ^ 2 - 1) /
          (Complex.normSq (p.z - r) + 1 ^ 2 + 1)) +
        _ * ((Complex.normSq (p.z + r) + 1 ^ 2 - 1) /
          (Complex.normSq (p.z + r) + 1 ^ 2 + 1)) =
        (Complex.normSq p.z + p.t ^ 2 - 1) / (Complex.normSq p.z + p.t ^ 2 + 1)
      rw [hA, hB]
      refine key _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) ?_
      rw [ea, eb, hr2]
      ring

end Published3.Hyperbolic
