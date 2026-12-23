import Canon.Knot.Standard
import Canon.Lemmas.Diagram.PlanePictures
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Links3.SeifertAlgorithm.BandOverWindow
import Canon.Lemmas.Links3.SeifertAlgorithm.Crossingless
import Canon.Lemmas.Links3.SeifertAlgorithm.NestedDomes
import Canon.Published3.SeifertAlgorithm.HalfTwistedBand.Sanity
import Canon.Published3.SeifertAlgorithm.Picture.Sanity
import Canon.Published3.SeifertAlgorithm.PictureSurface
import Canon.StandardForms.AlexanderBreadth.Sanity

/-!
# Tests of the surfaces over a Seifert state

* The surfaces of Seifert's algorithm for an oriented code are, up to isotopy, surfaces over a
  Seifert state, with one disc for each circle of the code.
* Such a surface contains its link and the Seifert circles, and off the windows it meets the plane
  of the diagram in these circles only.
* Without crossings it consists of disjoint discs on one side of the plane: a half sphere for the
  round circle, two domes for concentric circles; a flat disc does not qualify.
* Two discs joined by a half-twisted band lie over the figure-eight diagram of the unknot, for a
  knot below the plane and for a knot with one strand above and the other below the plane.
-/

namespace Published3

open scoped Manifold
open Set Diagram
open Diagram.PlaneDiagram (lift square)
open StandardForms.AlexanderBreadth
open Published3.Window

variable {n : ℕ} {P : PlaneDiagram n} {ι : Type*}
  {φ : P.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {C : ι → Set (EuclideanSpace ℝ (Fin 2))}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- Property. A union of discs and bands in the position of Seifert's algorithm for an oriented code
is a surface over a Seifert state, with one circle for each circle of the code. -/
theorem exists_isSeifertSurfaceOver {D : PD} {o : D.Orientation} (hP : P.IsProjectionOf L)
    (h : IsDiscBandPosition D o P L F) :
    ∃ (φ : P.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
      (C : D.Circle (D.seifertResolution o) → Set (EuclideanSpace ℝ (Fin 2))),
      IsSeifertSurfaceOver P φ C L F := by
  obtain ⟨ε, φ, w, Δ, β, hε, hw, hd, hL, hΔ, hdΔ, hz, hbd, hβ, rfl⟩ := h
  obtain ⟨h1, h2⟩ := isSeifertState_of_discs hw hd hΔ hdΔ (fun k z => (hz k z).2.2) hbd
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨φ, _, h1, hP, hL, Δ, fun x => β x '' square, fun k => ⟨hΔ k, h2 k⟩, hdΔ,
    fun k l z z' h h' => ?_, fun x => ?_, ?_, rfl⟩
  · have key : ∀ k z, ‖((z : Metric.closedBall (0 : ℂ) 1) : ℂ)‖ < 1 → 0 < ε * Δ k z 2 :=
      fun k z h => lt_of_le_of_ne (hz k z).1 fun e => h.ne ((hz k z).2.1
        (by simpa [hε2, ← mul_assoc] using congrArg (ε * ·) e.symm))
    nlinarith [mul_pos (key k z h) (key l z' h')]
  · obtain ⟨cβ, iβ, hmem, hr, hl, he⟩ := hβ x
    refine Window.exists_isHalfTwistedBand hP (hw x) (fun q hq hqx => ?_) cβ iβ
      (fun p hp => (hmem p hp).1) hr hl he fun q hq => ?_
    · by_contra hne
      exact disjoint_left.1 (hd (show (⟨q, hq⟩ : P.crossings) ≠ x from fun e =>
        hne (congrArg Subtype.val e))) ⟨_, ⟨by norm_num, by norm_num⟩, (hw ⟨q, hq⟩).2.2.1⟩ hqx
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hbd.superset ⟨q, Or.inr (mem_iUnion.2 ⟨x, hq⟩), rfl⟩)
      exact mem_iUnion.2 ⟨k, _, hk, vertProj_lift q 0⟩
  · rintro k x _ ⟨⟨z, rfl⟩, ⟨p, hp, e⟩⟩
    have h3 := ((hβ x).2.2.1 p hp).2.1
    rw [e] at h3
    have h4 := le_antisymm h3 (hz k z).1
    simpa [hε2, ← mul_assoc] using congrArg (ε * ·) h4

/-- Property. A surface which Seifert's algorithm builds from an oriented code, in the sense of
`StandardForms.AlexanderBreadth.IsSeifertAlgorithmSurface`, is up to a smooth isotopy of space a
surface over a Seifert state of a diagram with this code. -/
theorem exists_isotopic {D : PD} {o : D.Orientation} (h : IsSeifertAlgorithmSurface D o L F) :
    ∃ Φ L', ∃ P : PlaneDiagram n, ∃ φ,
      ∃ C : D.Circle (D.seifertResolution o) → Set (EuclideanSpace ℝ (Fin 2)),
        Knot.SmoothAmbientIsotopic (𝓡 3) id Φ ∧ (∀ i t, L' i t = Φ (L i t)) ∧ D.Presents o P ∧
          IsSeifertSurfaceOver P φ C L' (Φ '' F) := by
  obtain ⟨-, Φ, L', P, hΦ, hL, hP, hD, h⟩ := h
  obtain ⟨φ, C, h⟩ := exists_isSeifertSurfaceOver hP h
  exact ⟨Φ, L', P, φ, C, hΦ, hL, hD, h⟩

/-- Property. The numbering of the circles is immaterial. -/
theorem reindex {κ : Type*} (e : κ ≃ ι) (h : IsSeifertSurfaceOver P φ C L F) :
    IsSeifertSurfaceOver P φ (C ∘ e) L F := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hL, h0, δ, B, hδ, hd, hs, hB, hδB, rfl⟩ := h
  have hC : ⋃ i, (C ∘ e) i = ⋃ i, C i := e.surjective.iUnion_comp C
  refine ⟨⟨h1, h2, fun i => h3 (e i), h4.comp_of_injective e.injective, hC ▸ h5, hC ▸ h6⟩, hL, h0,
    δ ∘ e, B, fun i => hδ (e i), hd.comp_of_injective e.injective, fun i j => hs (e i) (e j),
    hC ▸ hB, fun i => hδB (e i), ?_⟩
  rw [← e.surjective.iUnion_comp fun i => range (δ i)]
  rfl

/-- Property. The link lies on the surface. -/
theorem carrier_subset {m : ℕ} {C : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsSeifertSurfaceOver P φ C L F) : L.carrier ⊆ F := by
  obtain ⟨⟨-, -, -, -, hd, -⟩, hL, h0, δ, B, hδ, -, -, hB, -, rfl⟩ := h
  intro p hp
  by_cases hx : ∃ x, vertProj p ∈ φ x '' square
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨a, b, ⟨-, -, β, -, -, hβ, -, h1, h2, -⟩, h3⟩ := hB x
    refine Or.inr (mem_iUnion.2 ⟨x, hβ ▸ ?_⟩)
    rcases h3.subset ⟨hp, hx⟩ with h4 | h4
    · exact image_mono (prod_mono_right (singleton_subset_iff.2 (by norm_num))) (h1.superset h4)
    · exact image_mono (prod_mono_right (singleton_subset_iff.2 (by norm_num))) (h2.superset h4)
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨h2, -⟩ := hd.superset ⟨mem_iUnion.2 ⟨i, t, hL.1 i t⟩, by simpa using hx⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h2
    refine Or.inl (mem_iUnion.2 ⟨k, image_subset_range _ _ ((hδ k).2.superset ⟨_, hk, ?_⟩)⟩)
    simp only
    rw [← h0 _ hp (not_exists.1 hx), lift_vertProj]

/-- Property. Off the windows the surface meets the plane of the diagram in the Seifert circles. -/
theorem inter_plane {m : ℕ} {C : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsSeifertSurfaceOver P φ C L F) :
    {p ∈ F | p 2 = 0 ∧ ∀ x, vertProj p ∉ φ x '' square} =
      (fun q => lift q 0) '' ((⋃ i, C i) \ ⋃ x, φ x '' square) := by
  obtain ⟨-, -, -, δ, B, hδ, -, hs, hB, -, rfl⟩ := h
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hp | hp, h0, hx⟩
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hp
      have hz : ‖(z : ℂ)‖ = 1 := by
        refine (mem_closedBall_zero_iff.1 z.2).antisymm (not_lt.1 fun hz => ?_)
        have := hs i i z z hz hz
        rw [h0, mul_zero] at this
        exact this.false
      obtain ⟨q, hq, e⟩ := (hδ i).2.subset ⟨z, hz, rfl⟩
      simp only at e
      rw [← e, vertProj_lift] at hx
      exact ⟨q, ⟨mem_iUnion.2 ⟨i, hq⟩, by simpa using hx⟩, e⟩
    · obtain ⟨x, hp⟩ := mem_iUnion.1 hp
      obtain ⟨a, b, ⟨-, -, -, -, -, -, h, -⟩, -⟩ := hB x
      exact absurd (h p hp) (hx x)
  · rintro _ ⟨q, ⟨hq, hx⟩, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    refine ⟨Or.inl (mem_iUnion.2 ⟨i, image_subset_range _ _ ((hδ i).2.superset ⟨q, hi, rfl⟩)⟩), rfl,
      fun x => ?_⟩
    rw [vertProj_lift]
    exact fun h => hx (mem_iUnion.2 ⟨x, h⟩)

/-- Property. The whole Seifert circles lie on the surface, also over the windows. -/
theorem circle_subset (h : IsSeifertSurfaceOver P φ C L F) (i : ι) :
    (fun q => lift q 0) '' C i ⊆ F := by
  obtain ⟨-, -, -, δ, B, hδ, -, -, -, -, rfl⟩ := h
  exact fun p hp => Or.inl (mem_iUnion.2 ⟨i, image_subset_range _ _ ((hδ i).2.superset hp)⟩)

/-- Property. Over a diagram without crossings the surface lies on one side of the plane. -/
theorem height_mul_nonneg {m : ℕ} {C : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P.crossings = ∅) (h : IsSeifertSurfaceOver P φ C L F) {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ F) (hq : q ∈ F) : 0 ≤ p 2 * q 2 := by
  obtain ⟨-, -, -, δ, B, hδ, -, hs, -, -, rfl⟩ := h
  have : IsEmpty P.crossings := isEmpty_coe_sort.2 hP
  rw [iUnion_of_empty (ι := P.crossings), union_empty] at hp hq
  have key : ∀ i z, δ i z 2 = 0 ∨ ‖(z : ℂ)‖ < 1 := fun i z => by
    refine (mem_closedBall_zero_iff.1 z.2).eq_or_lt.imp_left fun hz => ?_
    obtain ⟨q, -, e⟩ := (hδ i).2.subset ⟨z, hz, rfl⟩
    exact congrFun (congrArg WithLp.ofLp e.symm) 2
  obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨j, w, rfl⟩ := mem_iUnion.1 hq
  rcases key i z with hz | hz
  · rw [hz, zero_mul]
  · rcases key j w with hw | hw
    · rw [hw, mul_zero]
    · exact (hs i j z w hz hw).le

/-- Property. Over a diagram without crossings the surface is a family of disjoint discs, so it is
not connected if there are several circles. -/
theorem not_isPreconnected {m : ℕ} {C : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P.crossings = ∅) (h : IsSeifertSurfaceOver P φ C L F) (hm : 1 < m) :
    ¬ IsPreconnected F := by
  obtain ⟨-, -, -, δ, B, hδ, hd, -, -, -, rfl⟩ := h
  have : IsEmpty P.crossings := isEmpty_coe_sort.2 hP
  rw [iUnion_of_empty (ι := P.crossings), union_empty]
  intro hF
  have hc : ∀ i, IsClosed (range (δ i)) := fun i =>
    (isCompact_range (hδ i).1.continuous).isClosed
  let z : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, hm⟩
  have hij : j ≠ i := fun h => by simp [i, j] at h
  obtain ⟨p, -, h1, h2⟩ := isPreconnected_closed_iff.1 hF (range (δ i))
    (⋃ k : {k // k ≠ i}, range (δ k)) (hc i) (isClosed_iUnion_of_finite fun k => hc k)
    (iUnion_subset fun k => by
      by_cases hk : k = i
      · exact hk ▸ subset_union_left
      · exact subset_union_of_subset_right
          (subset_iUnion (fun k : {k // k ≠ i} => range (δ k)) ⟨k, hk⟩) _)
    ⟨δ i z, mem_iUnion.2 ⟨i, z, rfl⟩, z, rfl⟩
    ⟨δ j z, mem_iUnion.2 ⟨j, z, rfl⟩, mem_iUnion.2 ⟨⟨j, hij⟩, z, rfl⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 h2
  exact disjoint_left.1 (hd k.2) hk h1

/-- Example. The upper half of the unit sphere is a surface of Seifert's algorithm for the round
circle. -/
theorem isSeifertSurfaceOver_hemisphere
    (φ : Example.roundPlane.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSeifertSurfaceOver Example.roundPlane φ (fun i => range (Example.roundPlane i)) Knot.unknot
      {p | ‖p‖ = 1 ∧ 0 ≤ p 2} := by
  have hP := Example.roundPlane_crossings
  have : IsEmpty Example.roundPlane.crossings := isEmpty_coe_sort.2 hP
  have hn : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := fun p => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hc : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hb : ∀ z : Metric.closedBall (0 : ℂ) 1, 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := fun z => by
    nlinarith [norm_nonneg (z : ℂ), mem_closedBall_zero_iff.1 z.2]
  let δ : Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3) := fun z =>
    lift !₂[(z : ℂ).re, (z : ℂ).im] √(1 - ‖(z : ℂ)‖ ^ 2)
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨Crossingless.isSeifertState hP φ, Example.roundPlane_isProjectionOf_unknot, ?_,
    fun _ => δ, isEmptyElim, fun i => ⟨?_, ?_⟩, fun i j h => absurd (Subsingleton.elim i j) h, ?_,
    isEmptyElim, fun _ => isEmptyElim, ?_⟩
  · intro p hp _
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    rfl
  · refine (Continuous.isClosedEmbedding ?_ fun z w h => ?_).isEmbedding
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    · have h1 := (lift_inj.1 h).1
      exact Subtype.ext (Complex.ext (congrFun (congrArg WithLp.ofLp h1) 0)
        (congrFun (congrArg WithLp.ofLp h1) 1))
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz : ‖(z : ℂ)‖ = 1 := hz
      have h0 : (z : ℂ) ≠ 0 := fun h0 => by simp [h0] at hz
      refine ⟨_, ⟨Complex.arg z, rfl⟩, lift_inj.2 ⟨?_, by simp [hz]⟩⟩
      ext i
      fin_cases i <;> simp [Example.roundPlane_apply, roundCurve, hz, Complex.sin_arg,
        Complex.cos_arg h0]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      have ht : ‖(⟨Real.cos t, Real.sin t⟩ : ℂ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hc, Real.cos_sq_add_sin_sq, one_pow]
      exact ⟨⟨_, mem_closedBall_zero_iff.2 ht.le⟩, ht, lift_inj.2 ⟨rfl, by simp [ht]⟩⟩
  · intro i j z w hz hw
    have : ∀ z : ℂ, ‖z‖ < 1 → 0 < √(1 - ‖z‖ ^ 2) := fun z hz =>
      Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])
    exact mul_pos (this z hz) (this w hw)
  · rw [iUnion_of_empty (ι := Example.roundPlane.crossings), union_empty, iUnion_const]
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2 = 1 - p 2 ^ 2 := by
        have := hn p
        rw [hc]
        rw [h1] at this
        linarith
      refine ⟨⟨⟨p 0, p 1⟩, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
      · nlinarith [norm_nonneg (⟨p 0, p 1⟩ : ℂ), sq_nonneg (p 2)]
      · show lift !₂[p 0, p 1] √(1 - ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2) = p
        rw [h3, sub_sub_cancel, Real.sqrt_sq h2]
        exact lift_vertProj p
    · rintro ⟨z, rfl⟩
      refine ⟨?_, Real.sqrt_nonneg _⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hn]
      show (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 + √(1 - ‖(z : ℂ)‖ ^ 2) ^ 2 = 1 ^ 2
      rw [Real.sq_sqrt (hb z), hc]
      ring

/-- Example. Two domes, one above the other, are a surface of Seifert's algorithm for two concentric
circles. -/
theorem exists_isSeifertSurfaceOver_domes
    (φ : Example.nestedPlane.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) :
    ∃ L, IsSeifertSurfaceOver Example.nestedPlane φ (fun i => range (Example.nestedPlane i)) L
      (⋃ l, range (NestedDomes.dome ![1, 2] l)) := by
  have hP := PlaneDiagram.crossings_nestedPlane
  have : IsEmpty Example.nestedPlane.crossings := isEmpty_coe_sort.2 hP
  obtain ⟨L, hL, h0⟩ := Crossingless.exists_isProjectionOf hP 0
  refine ⟨L, Crossingless.isSeifertState hP φ, hL, ?_, NestedDomes.dome ![1, 2], isEmptyElim,
    fun i => ⟨NestedDomes.isEmbedding_dome i, NestedDomes.dome_rim i⟩,
    NestedDomes.pairwise_disjoint_dome fun r hr => ?_, fun i j z w hz hw => ?_,
    isEmptyElim, fun _ => isEmptyElim, ?_⟩
  · intro p hp _
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    rw [h0]
    rfl
  · simp
    nlinarith [hr.1]
  · have : ∀ l : Fin 2, ∀ z : ℂ, ‖z‖ < 1 → 0 < (![1, 2] : Fin 2 → ℝ) l * (1 - ‖z‖ ^ 2) :=
      fun l z hz => mul_pos (by fin_cases l <;> simp) (by nlinarith [norm_nonneg z])
    exact mul_pos (this i z hz) (this j w hw)
  · rw [iUnion_of_empty (ι := Example.nestedPlane.crossings), union_empty]

/-- Example. Over the figure-eight diagram of the unknot there is such a surface: two discs joined
by a half-twisted band. -/
theorem exists_isSeifertSurfaceOver_kink :
    ∃ φ, ∃ C : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)), ∃ F,
      IsSeifertSurfaceOver Example.kinkPlane φ C SeifertKink.link F := by
  obtain ⟨-, hP, h⟩ := Sanity.isDiscBandPosition_kink
  obtain ⟨φ, C, h⟩ := exists_isSeifertSurfaceOver hP h
  exact ⟨φ, _, _, reindex (Fintype.equivFinOfCardEq SeifertKink.card_seifertCircles).symm h⟩

/-- Example. The strands may lie on different sides of the plane: over the figure-eight diagram
there is a knot with one strand above and the other strand below the plane, and a surface for it. -/
theorem exists_isSeifertSurfaceOver_above_below :
    ∃ L φ, ∃ C : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)), ∃ F,
      IsSeifertSurfaceOver Example.kinkPlane φ C L F ∧ (∃ p ∈ L.carrier, 0 < p 2) ∧
        ∃ p ∈ L.carrier, p 2 < 0 := by
  obtain ⟨-, -, -, -, ca, cb, a0, a1, b0, b1, hab, -⟩ := StateKink.isCrossingBox
  have hab0 := hab 0 (by norm_num)
  have hne : Nonempty Example.kinkPlane.crossings :=
    ⟨⟨0, by rw [Example.kinkPlane_crossings]; rfl⟩⟩
  have hbd : (⋃ j, SeifertKink.dome j '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => lift q 0) ''
      (((⋃ i, range (Example.kinkPlane i)) \ ⋃ _ : Example.kinkPlane.crossings,
        SeifertKink.window '' square) ∪ ⋃ _ : Example.kinkPlane.crossings,
          smoothingArcs SeifertKink.window fun _ => 1) := by
    rw [iUnion_const, iUnion_const, SeifertKink.dome_boundary_eq, smoothingArcs]
  obtain ⟨h1, h2⟩ := isSeifertState_of_discs (P := Example.kinkPlane) (w := fun _ _ => 1)
    (φ := fun _ => SeifertKink.window)
    (fun x => SeifertKink.eq_zero_of_mem_crossings x ▸ Sanity.isWindow_kink)
    (fun x y h => absurd (Subtype.ext ((SeifertKink.eq_zero_of_mem_crossings x).trans
      (SeifertKink.eq_zero_of_mem_crossings y).symm)) h) SeifertKink.isEmbedding_dome
    SeifertKink.pairwise_disjoint_dome (fun k z => (SeifertKink.dome_height k z).2.2) hbd
  have hL := carrier_inter (σ := fun y => y / 4) (τ := fun y => y / 4 + Real.pi)
    StateKink.isProjectionOf SeifertKink.window_injOn (i := 0) (j := 0)
    (not_sameParam (P := Example.kinkPlane) SeifertKink.window_injOn
      (fun x _ y _ h => by show x / 4 < y / 4; linarith)
      (fun x _ y _ h => by show x / 4 + Real.pi < y / 4 + Real.pi; linarith)
      (by fun_prop) (by fun_prop) fun y _ => SeifertKink.kinkPlane_diagonals y)
    (fun q hq _ =>
      (SeifertKink.eq_zero_of_mem_crossings ⟨q, hq⟩).trans SeifertKink.window_zero.symm)
    SeifertKink.range_inter_window fun y _ => SeifertKink.kinkPlane_diagonals y
  refine ⟨StateKink.link, fun _ => SeifertKink.window, _, _, ⟨h1, StateKink.isProjectionOf, ?_,
    SeifertKink.dome, fun _ => _, fun k => ⟨SeifertKink.isEmbedding_dome k, h2 k⟩,
    SeifertKink.pairwise_disjoint_dome, ?_, fun x => ⟨StateKink.over, StateKink.under,
      isHalfTwistedBand_segments SeifertKink.continuous_window.continuousOn
        SeifertKink.window_injOn ca.continuousOn cb.continuousOn ⟨a0, a1, b0, b1⟩
          (hab0.2.trans hab0.1).ne' ?_, ?_⟩, ?_, rfl⟩, ?_, ?_⟩
  · intro p hp hout
    rw [StateKink.carrier_link] at hp
    obtain ⟨t, rfl⟩ := hp
    have h3 : Example.kinkPlane 0 t ∈ range (Example.kinkPlane 0) \ SeifertKink.window '' square :=
      ⟨⟨t, rfl⟩, StateKink.vertProj_curve t ▸ hout hne.some⟩
    rw [SeifertKink.diff_window_eq] at h3
    have h4 : StateKink.c < |Real.sin t| := not_le.1 fun h =>
      h3.2 (StateKink.vertProj_curve t ▸ StateKink.mem_chart_of_abs_sin_le h)
    refine StateKink.height_eq_zero (abs_le_of_sq_le_sq ?_ StateKink.C_pos.le)
    nlinarith [Real.sin_sq_add_cos_sq t, StateKink.c_sq_add_C_sq, sq_abs (Real.sin t),
      StateKink.c_pos]
  · have h3 : ∀ j (z : Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → 0 < SeifertKink.dome j z 2 :=
      fun j z hz => lt_of_le_of_ne (SeifertKink.dome_height j z).1 fun e =>
        hz.ne ((SeifertKink.dome_height j z).2.1 e.symm)
    exact fun i j z w hz hw => mul_pos (h3 i z hz) (h3 j w hw)
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have h3 : SeifertKink.window (x, y) ∈ smoothingArcs SeifertKink.window fun _ => 1 := by
      rcases hx with rfl | rfl
      exacts [Or.inr ⟨y, hy, rfl⟩, Or.inl ⟨y, hy, rfl⟩]
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hbd.superset ⟨_, Or.inr (mem_iUnion.2 ⟨hne.some, h3⟩), rfl⟩)
    exact mem_iUnion.2 ⟨k, _, hk, vertProj_lift _ 0⟩
  · refine hL.trans (congrArg₂ _ rfl (image_congr fun y _ => ?_))
    show lift _ (StateKink.height (Real.cos (y / 4 + Real.pi))) = _
    rw [Real.cos_add_pi]
    rfl
  · rintro k x _ ⟨⟨z, rfl⟩, p, hp, e⟩
    have h3 : Real.sin (p.1 / 4) = StateKink.sign k * StateKink.dist' z :=
      congrFun (congrArg WithLp.ofLp e) 0
    have h4 : |p.1| = 1 := by
      refine (abs_le.2 hp.1).antisymm (not_lt.1 fun h => ?_)
      obtain ⟨h5, h6⟩ := abs_lt.1 h
      have hpi := Real.pi_gt_three
      have hm : ∀ {u : ℝ}, |u| ≤ 1 → u / 4 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun hu =>
        ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
      have h7 := Real.strictMonoOn_sin (hm h.le) (hm abs_one.le) (by linarith : p.1 / 4 < 1 / 4)
      have h8 := Real.strictMonoOn_sin (hm (u := -1) (by norm_num)) (hm h.le) (by linarith)
      rw [neg_div, Real.sin_neg] at h8
      have h9 := StateKink.c_le_dist' z
      change Real.sin (1 / 4) ≤ _ at h9
      rw [h3] at h7 h8
      unfold StateKink.sign at h7 h8
      split_ifs at h7 h8 <;> linarith
    rw [← e]
    show (1 + p.2) / 2 * StateKink.over p.1 + (1 - p.2) / 2 * StateKink.under (-p.1) = 0
    rcases eq_or_eq_neg_of_abs_eq h4 with h | h <;> rw [h]
    · rw [a1, b0, mul_zero, mul_zero, add_zero]
    · rw [a0, neg_neg, b1, mul_zero, mul_zero, add_zero]
  · refine ⟨StateKink.curve 0, StateKink.carrier_link ▸ mem_range_self 0, ?_⟩
    show 0 < StateKink.height (Real.cos 0)
    simpa [StateKink.over] using hab0.1
  · refine ⟨StateKink.curve Real.pi, StateKink.carrier_link ▸ mem_range_self _, ?_⟩
    show StateKink.height (Real.cos Real.pi) < 0
    simpa [StateKink.under] using hab0.2

/-- Non-example. The flat disc is not a surface over the round circle: its interior would have to
leave the plane. -/
theorem not_isSeifertSurfaceOver_flat {m : ℕ} {C : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    {φ : Example.roundPlane.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} :
    ¬ IsSeifertSurfaceOver Example.roundPlane φ C Knot.unknot {p | ‖p‖ ≤ 1 ∧ p 2 = 0} := by
  intro h
  have hC := ((isSeifertState_iff_of_crossings_eq_empty Example.roundPlane_crossings).1 h.1).2.2
  have : IsEmpty Example.roundPlane.crossings := isEmpty_coe_sort.2 Example.roundPlane_crossings
  obtain ⟨q, ⟨hq, -⟩, e⟩ := (inter_plane h).subset (show (0 : EuclideanSpace ℝ (Fin 3)) ∈ _ from
    ⟨⟨by simp, rfl⟩, rfl, isEmptyElim⟩)
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hC ▸ hq)
  have h1 := norm_roundCurve t
  rw [show roundCurve t = 0 from (lift_inj.1 (e.trans (lift_vertProj 0).symm)).1.trans (by
    ext i; fin_cases i <;> rfl), norm_zero] at h1
  exact zero_ne_one h1

end Published3
