/-
Tests for surgery of a surface along a disc.
-/
import Canon.Lemmas.Links3.Surface.TorusHole
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Published3.Surface.DiscSurgery

/-!
# Tests for `Published3.IsSurgeryAlongDisc`

* Examples: surgery of a torus along a meridian disc gives a sphere; surgery of a sphere along a
  disc inside it gives two spheres.
* Properties: the disc meets the old surface in its boundary circle and misses the new one; the two
  surfaces agree away from the disc and are closed together; homeomorphisms carry surgeries to
  surgeries.
-/

namespace Published3.DiscSurgerySanity

open Set Topology Metric

section General

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S D S' : Set M}

/-- One surgers along an embedded disc that meets the surface exactly in its boundary circle. -/
theorem disc (h : IsSurgeryAlongDisc S D S') :
    ∃ d : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M, IsEmbedding d ∧ range d = D ∧
      ∀ x, d x ∈ S ↔ ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  obtain ⟨e, he, hS, rfl, -⟩ := h
  have h1 : IsEmbedding fun x : EuclideanSpace ℝ (Fin 2) => (x, (0 : ℝ)) :=
    Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst (by fun_prop)
  refine ⟨fun x => e (x, 0), (he.isEmbedding.comp h1).comp IsEmbedding.subtypeVal, ?_,
    fun x => hS _⟩
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x, 0), ⟨mem_closedBall_zero_iff.1 x.2, rfl⟩, rfl⟩
  · rintro ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
    exact ⟨⟨x, mem_closedBall_zero_iff.2 hx⟩, rfl⟩

/-- The new surface avoids the disc. -/
theorem disjoint (h : IsSurgeryAlongDisc S D S') : Disjoint D S' := by
  obtain ⟨e, he, hS, rfl, rfl⟩ := h
  rw [disjoint_left]
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ (⟨-, h1⟩ | ⟨q', ⟨-, hq'⟩, h1⟩)
  · exact h1 ⟨q, by simp [hq], rfl⟩
  · rw [he.injective h1, hq] at hq'
    norm_num at hq'

/-- The new surface is closed in `M` if the old one is. -/
theorem isClosed [T2Space M] (h : IsSurgeryAlongDisc S D S') (hS : IsClosed S) : IsClosed S' := by
  obtain ⟨e, he, -, -, rfl⟩ := h
  have h1 : IsOpen (e '' {q | |q.2| < 1}) :=
    he.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have h2 : {q : EuclideanSpace ℝ (Fin 2) × ℝ | ‖q.1‖ ≤ 1 ∧ |q.2| = 1} =
      closedBall 0 1 ×ˢ sphere 0 1 := by
    ext q
    simp
  rw [h2, sdiff_eq]
  exact (hS.inter h1.isClosed_compl).union
    (((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).image he.continuous).isClosed

/-- The two surfaces agree outside a compact neighbourhood of the disc. -/
theorem exists_isCompact (h : IsSurgeryAlongDisc S D S') :
    ∃ K, IsCompact K ∧ D ⊆ interior K ∧ S \ K = S' \ K := by
  obtain ⟨e, he, hS, rfl, rfl⟩ := h
  refine ⟨e '' closedBall 0 2 ×ˢ closedBall 0 2,
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image he.continuous, ?_, ?_⟩
  · refine Subset.trans ?_ (interior_maximal (image_mono
      (prod_mono ball_subset_closedBall ball_subset_closedBall))
      (he.isOpenMap _ (isOpen_ball.prod isOpen_ball)))
    rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨q, ⟨mem_ball_zero_iff.2 (h1.trans_lt one_lt_two), by simp [h2]⟩, rfl⟩
  · ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inl ⟨h1, ?_⟩, h2⟩
      rintro ⟨q, h3, rfl⟩
      refine h2 ⟨q, ⟨mem_closedBall_zero_iff.2 (by rw [(hS q).1 h1]; norm_num),
        mem_closedBall_zero_iff.2 (h3.le.trans one_le_two)⟩, rfl⟩
    · rintro ⟨h1 | ⟨q, ⟨h1, h3⟩, rfl⟩, h2⟩
      · exact ⟨h1.1, h2⟩
      · exact absurd ⟨q, ⟨mem_closedBall_zero_iff.2 (h1.trans one_le_two),
          mem_closedBall_zero_iff.2 (h3.le.trans one_le_two)⟩, rfl⟩ h2

/-- A surgery changes the surface. -/
theorem ne (h : IsSurgeryAlongDisc S D S') : S' ≠ S := by
  rintro rfl
  have h1 := disjoint h
  obtain ⟨e, -, hS, rfl, -⟩ := h
  exact disjoint_left.1 h1 ⟨(EuclideanSpace.single 0 1, 0), by simp, rfl⟩ ((hS _).2 (by simp))

/-- A homeomorphism carries surgeries to surgeries. -/
theorem image (h : IsSurgeryAlongDisc S D S') (φ : M ≃ₜ N) :
    IsSurgeryAlongDisc (φ '' S) (φ '' D) (φ '' S') := by
  obtain ⟨e, he, hS, rfl, rfl⟩ := h
  refine ⟨φ ∘ e, φ.isOpenEmbedding.comp he, fun q => ?_, (image_comp _ _ _).symm, ?_⟩
  · rw [← hS q]
    exact φ.injective.mem_set_image
  · rw [image_union, image_sdiff φ.injective, image_comp, image_comp]

end General

section Examples

/-- The boundary of a bounded convex body is a sphere. -/
theorem isOfType_frontier {K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hb : Bornology.IsBounded K) :
    Surface.IsOfType (frontier K) 0 0 0 := by
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 : (interior (L '' K)).Nonempty := by
    have h := hi.image L.toHomeomorph
    rwa [L.toHomeomorph.image_interior] at h
  obtain ⟨h, -, -, h2⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hc.linear_image L.toLinearMap) h1 (L.lipschitz.isBounded_image hb)
  have h3 : (L.toHomeomorph.trans h) '' frontier K = Surface.standard 0 :=
    (image_comp h L.toHomeomorph _).trans
      ((congrArg (h '' ·) (L.toHomeomorph.image_frontier K)).trans
        (h2.trans Surface.standard_zero_eq_sphere.symm))
  exact Surface.isOfType_of_homeomorph_standard
    (((L.toHomeomorph.trans h).image (frontier K)).trans (Homeomorph.setCongr h3))

/-- The boundary of a round box is a sphere. -/
theorem isOfType_frontier_box {a b : ℝ} (hab : a < b) :
    Surface.IsOfType (frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc a b)) 0 0 0 := by
  refine isOfType_frontier ((convex_closedBall _ _).prod (convex_Icc _ _)) ?_
    (isBounded_closedBall.prod (isBounded_Icc _ _))
  rw [interior_prod_eq, interior_Icc]
  exact ((nonempty_ball.2 one_pos).mono ball_subset_interior_closedBall).prod (nonempty_Ioo.2 hab)

/-- The boundary of a round box. -/
theorem mem_frontier_box {a b : ℝ} (hab : a < b) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    q ∈ frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc a b) ↔
      (‖q.1‖ ≤ 1 ∧ (q.2 = a ∨ q.2 = b)) ∨ (‖q.1‖ = 1 ∧ a ≤ q.2 ∧ q.2 ≤ b) := by
  rw [frontier_prod_eq, frontier_Icc hab.le, frontier_closedBall _ one_ne_zero, closure_Icc,
    isClosed_closedBall.closure_eq]
  simp

/-- The points of the boundaries of the two halves of a box, by their radius `n` and height `s`. -/
theorem halves_iff (n s : ℝ) : ((n ≤ 1 ∧ (s = -2 ∨ s = -1) ∨ n = 1 ∧ -2 ≤ s ∧ s ≤ -1) ∨
      (n ≤ 1 ∧ (s = 1 ∨ s = 2) ∨ n = 1 ∧ 1 ≤ s ∧ s ≤ 2)) ↔
    (((n ≤ 1 ∧ (s = -2 ∨ s = 2) ∨ n = 1 ∧ -2 ≤ s ∧ s ≤ 2) ∧ ¬ (-1 < s ∧ s < 1)) ∨
      (n ≤ 1 ∧ (s = 1 ∨ s = -1))) := by
  grind (splits := 30)

/-- **A sphere becomes two spheres.**  The boundary of a round box is surgered along a disc that
cuts the box in two. -/
theorem sphere_cut : IsSurgeryAlongDisc
    (frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-2 : ℝ) 2))
    (closedBall 0 1 ×ˢ {0})
    (frontier (closedBall 0 1 ×ˢ Icc (-2) (-1)) ∪ frontier (closedBall 0 1 ×ˢ Icc 1 2)) := by
  -- the height of the box as a coordinate on the line
  let θ : ℝ → ℝ := fun t => 4 / Real.pi * Real.arctan t
  have hpi : 0 < 4 / Real.pi := by positivity
  have hθ : IsOpenEmbedding θ :=
    (Homeomorph.mulLeft₀ (4 / Real.pi) hpi.ne').isOpenEmbedding.comp
      (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl)
  have hmono : StrictMono θ := fun s t hst =>
    (mul_lt_mul_iff_right₀ hpi).2 (Real.arctan_strictMono hst)
  have h0 : θ 0 = 0 := by simp [θ]
  have h1 : θ 1 = 1 := by
    simp only [θ, Real.arctan_one]
    field_simp
  have h1' : θ (-1) = -1 := by
    simp only [θ, Real.arctan_neg, Real.arctan_one]
    field_simp
  have h2 : ∀ t, -2 < θ t ∧ θ t < 2 := by
    intro t
    have h3 : 4 / Real.pi * (Real.pi / 2) = 2 := by field_simp; norm_num
    have h4 := (mul_lt_mul_iff_right₀ hpi).2 (Real.neg_pi_div_two_lt_arctan t)
    have h5 := (mul_lt_mul_iff_right₀ hpi).2 (Real.arctan_lt_pi_div_two t)
    constructor <;> simp only [θ] <;> linarith
  have hsurj : ∀ s, |s| ≤ 1 → ∃ t, θ t = s := by
    intro s hs
    have h3 := abs_le.1 hs
    refine ⟨Real.tan (Real.pi / 4 * s), ?_⟩
    simp only [θ]
    rw [Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    field_simp
  have hlt : ∀ t, |θ t| < 1 ↔ |t| < 1 := by
    intro t
    have e1 := hmono.lt_iff_lt (a := -1) (b := t)
    have e2 := hmono.lt_iff_lt (a := t) (b := 1)
    rw [h1'] at e1
    rw [h1] at e2
    rw [abs_lt, abs_lt, e1, e2]
  have heq : ∀ t, |θ t| = 1 ↔ |t| = 1 := by
    intro t
    have e1 := hmono.injective.eq_iff (a := t) (b := -1)
    have e2 := hmono.injective.eq_iff (a := t) (b := 1)
    rw [h1'] at e1
    rw [h1] at e2
    rw [abs_eq zero_le_one, abs_eq zero_le_one, e1, e2]
  have himg : ∀ P : EuclideanSpace ℝ (Fin 2) × ℝ → Prop, (∀ p, P p → |p.2| ≤ 1) →
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => (q.1, θ q.2)) '' {q | P (q.1, θ q.2)} =
        {p | P p} := by
    intro P hP
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      obtain ⟨t, ht⟩ := hsurj p.2 (hP _ hp)
      have h3 : (p.1, θ t) = p := Prod.ext rfl ht
      exact ⟨(p.1, t), h3.symm ▸ hp, h3⟩
  refine ⟨fun q => (q.1, θ q.2), IsOpenEmbedding.id.prodMap hθ, fun q => ?_, ?_, ?_⟩
  · rw [mem_frontier_box (by norm_num)]
    have h3 := h2 q.2
    constructor
    · rintro (⟨-, h4 | h4⟩ | h4)
      · exact absurd h4 h3.1.ne'
      · exact absurd h4 h3.2.ne
      · exact h4.1
    · exact fun h4 => Or.inr ⟨h4, h3.1.le, h3.2.le⟩
  · have h3 := himg (fun p => ‖p.1‖ ≤ 1 ∧ p.2 = 0) fun p hp => by simp [hp.2]
    have h4 : ∀ t, θ t = 0 ↔ t = 0 := fun t => by
      rw [← hmono.injective.eq_iff (a := t) (b := 0), h0]
    simp only [h4] at h3
    rw [h3]
    ext q
    simp
  · have h3 := himg (fun p => |p.2| < 1) fun p hp => le_of_lt hp
    have h4 := himg (fun p => ‖p.1‖ ≤ 1 ∧ |p.2| = 1) fun p hp => hp.2.le
    simp only [hlt] at h3
    simp only [heq] at h4
    rw [h3, h4]
    ext ⟨x, s⟩
    simp only [mem_union, mem_sdiff, mem_frontier_box (show (-2 : ℝ) < -1 by norm_num),
      mem_frontier_box (show (1 : ℝ) < 2 by norm_num),
      mem_frontier_box (show (-2 : ℝ) < 2 by norm_num), mem_ofPred_eq, abs_lt, abs_eq zero_le_one]
    exact halves_iff ‖x‖ s

/-- The coordinate `t ↦ exp (2 i arctan t)` of the circle: the points with `|t| < 1` are those of
the right half of the circle. -/
theorem exp_re (t : ℝ) : (Circle.exp (2 * Real.arctan t) : ℂ).re = (1 - t ^ 2) / (1 + t ^ 2) := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

/-- The points of the right half of the circle have such a coordinate. -/
theorem exists_exp_eq {z : Circle} (hz : 0 ≤ (z : ℂ).re) :
    ∃ t, Circle.exp (2 * Real.arctan t) = z := by
  have h := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hz)
  refine ⟨Real.tan (Complex.arg z / 2), ?_⟩
  rw [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]

/-- **A torus becomes a sphere.**  In the open solid torus `Circle × ℝ²` the standard torus is
surgered along a meridian disc. -/
theorem torus_cut : IsSurgeryAlongDisc {p : Circle × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ = 1}
    {p | p.1 = 1 ∧ ‖p.2‖ ≤ 1}
    {p | ((p.1 : ℂ).re ≤ 0 ∧ ‖p.2‖ = 1) ∨ ((p.1 : ℂ).re = 0 ∧ ‖p.2‖ ≤ 1)} := by
  have hlt : ∀ t, |t| < 1 ↔ 0 < (Circle.exp (2 * Real.arctan t) : ℂ).re := by
    intro t
    rw [exp_re, lt_div_iff₀ (by positivity), zero_mul, sub_pos, sq_lt_one_iff_abs_lt_one]
  have heq : ∀ t, |t| = 1 ↔ (Circle.exp (2 * Real.arctan t) : ℂ).re = 0 := by
    intro t
    have h : (1 + t ^ 2) ≠ 0 := by positivity
    rw [exp_re, div_eq_zero_iff, or_iff_left h, sub_eq_zero, eq_comm (a := (1 : ℝ)), sq_eq_one_iff,
      abs_eq zero_le_one]
  have himg : ∀ P : Circle × EuclideanSpace ℝ (Fin 2) → Prop, (∀ p, P p → 0 ≤ (p.1 : ℂ).re) →
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => (Circle.exp (2 * Real.arctan q.2), q.1)) ''
        {q | P (Circle.exp (2 * Real.arctan q.2), q.1)} = {p | P p} := by
    intro P hP
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      obtain ⟨t, ht⟩ := exists_exp_eq (hP _ hp)
      have h3 : (Circle.exp (2 * Real.arctan t), p.2) = p := Prod.ext ht rfl
      exact ⟨(p.2, t), h3.symm ▸ hp, h3⟩
  refine ⟨fun q => (Circle.exp (2 * Real.arctan q.2), q.1),
    (isOpenEmbedding_exp_two_mul_arctan.prodMap IsOpenEmbedding.id).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding, fun q => Iff.rfl, ?_, ?_⟩
  · rw [← himg (fun p => p.1 = 1 ∧ ‖p.2‖ ≤ 1) fun p hp => by simp [hp.1]]
    refine congrArg _ (ext fun q => ?_)
    have h := isOpenEmbedding_exp_two_mul_arctan.injective.eq_iff (a := q.2) (b := 0)
    rw [Real.arctan_zero, mul_zero, Circle.exp_zero] at h
    exact and_comm.trans (and_congr_right' h)
  · have h3 := himg (fun p => 0 < (p.1 : ℂ).re) fun p hp => le_of_lt hp
    have h4 := himg (fun p => ‖p.2‖ ≤ 1 ∧ (p.1 : ℂ).re = 0) fun p hp => hp.2.ge
    simp only [← hlt] at h3
    simp only [← heq] at h4
    rw [h3, h4]
    ext ⟨z, x⟩
    simp only [mem_union, mem_sdiff, mem_ofPred_eq, not_lt]
    tauto

/-- The standard torus of the open solid torus. -/
theorem isOfType_torus :
    Surface.IsOfType {p : Circle × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ = 1} 1 0 0 := by
  have h : {p : Circle × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ = 1} = univ ×ˢ sphere 0 1 := by
    ext p
    simp
  exact Surface.isOfType_of_homeomorph_standard ((Homeomorph.setCongr h).trans
    ((Homeomorph.Set.prod univ (sphere 0 1)).trans (((Homeomorph.Set.univ Circle).prodCongr
      Circle.homeomorphEuclideanSphere.symm).trans Surface.torusHomeomorphStandard)))

/-- The new surface of this example is a sphere. -/
theorem isOfType_torus_cut : Surface.IsOfType {p : Circle × EuclideanSpace ℝ (Fin 2) |
    ((p.1 : ℂ).re ≤ 0 ∧ ‖p.2‖ = 1) ∨ ((p.1 : ℂ).re = 0 ∧ ‖p.2‖ ≤ 1)} 0 0 0 := by
  -- the left half of the solid torus is a round box
  let j : EuclideanSpace ℝ (Fin 2) × ℝ → Circle × EuclideanSpace ℝ (Fin 2) := fun q =>
    (Circle.exp Real.pi * Circle.exp (2 * Real.arctan q.2), q.1)
  have hj : IsEmbedding j := ((((Homeomorph.mulLeft (Circle.exp Real.pi)).isOpenEmbedding.comp
    isOpenEmbedding_exp_two_mul_arctan).prodMap IsOpenEmbedding.id).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding).isEmbedding
  have hre : ∀ z : Circle, ((Circle.exp Real.pi * z : Circle) : ℂ).re = - (z : ℂ).re := by
    intro z
    simp [Circle.coe_exp]
  have himg : j '' frontier (closedBall 0 1 ×ˢ Icc (-1) 1) =
      {p | ((p.1 : ℂ).re ≤ 0 ∧ ‖p.2‖ = 1) ∨ ((p.1 : ℂ).re = 0 ∧ ‖p.2‖ ≤ 1)} := by
    have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
    ext ⟨z, x⟩
    constructor
    · rintro ⟨⟨y, t⟩, hq, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      rw [mem_frontier_box (by norm_num)] at hq
      simp only [j, mem_ofPred_eq, hre, exp_re]
      rcases hq with ⟨h2, rfl | rfl⟩ | ⟨h2, h3, h4⟩
      · exact Or.inr ⟨by norm_num, h2⟩
      · exact Or.inr ⟨by norm_num, h2⟩
      · exact Or.inl ⟨neg_nonpos.2 (div_nonneg (by nlinarith) (hpos t).le), h2⟩
    · intro h
      have hz : (z : ℂ).re ≤ 0 := h.elim And.left fun h => h.1.le
      have h1 := hre ((Circle.exp Real.pi)⁻¹ * z)
      rw [mul_inv_cancel_left] at h1
      obtain ⟨t, ht⟩ := exists_exp_eq (z := (Circle.exp Real.pi)⁻¹ * z) (by linarith)
      rw [← ht, exp_re] at h1
      refine ⟨(x, t), (mem_frontier_box (by norm_num) _).2 ?_, Prod.ext (by simp [j, ht]) rfl⟩
      rcases h with h | h
      · have h2 : 0 ≤ 1 - t ^ 2 := by
          by_contra h3
          linarith [div_neg_of_neg_of_pos (not_le.1 h3) (hpos t)]
        exact Or.inr ⟨h.2, abs_le.1 ((sq_le_one_iff_abs_le_one t).1 (by linarith))⟩
      · have h2 : 1 - t ^ 2 = 0 :=
          (div_eq_zero_iff.1 (neg_eq_zero.1 (h1.symm.trans h.1))).resolve_right (hpos t).ne'
        exact Or.inl ⟨h.2, (sq_eq_one_iff.1 (sub_eq_zero.1 h2).symm).symm⟩
  exact himg ▸ (isOfType_frontier_box (by norm_num)).of_homeomorph (hj.homeomorphImage _)

end Examples

end Published3.DiscSurgerySanity
