import Canon.Knot.SeifertSurface.Sanity
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Published2.SuturedManifold.SeifertComplement
import Canon.Sutured.Basic.Sanity

/-!
# Tests for the sutured manifold complementary to a Seifert surface

The complement of the disc bounded by the unknot in the 3-sphere is the ball with one suture. The
surface and the complement meet in the link, and both parts `R₊` and `R₋` of the boundary are copies
of the surface, so that the ball is the complement of no surface of positive genus.
-/

namespace Published2.SeifertComplementTests

open scoped Manifold ContDiff
open Set Topology SuturedManifold Sutured.Test Manifold

noncomputable section

/-- The reflection of the 3-sphere in the hyperplane of the first three coordinates. -/
def flip (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[x.1 0, x.1 1, x.1 2, -x.1 3], by
    have h := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simpa using h⟩

theorem flip_flip (x) : flip (flip x) = x :=
  Subtype.ext (by ext i; fin_cases i <;> simp [flip])

theorem continuous_flip : Continuous flip := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The ball as the inner hemisphere. -/
def inner (v : ClosedBall 3) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv v.val

theorem continuous_inner : Continuous inner :=
  Knot.continuous_stereoInv.comp ClosedBall.continuous_val

theorem inner_injective : Function.Injective inner := fun _ _ h =>
  ClosedBall.ext (Knot.stereoInv_injective h)

theorem inner_two (v : ClosedBall 3) : (inner v).1 2 = 2 * v.val 2 / (‖v.val‖ ^ 2 + 1) := by
  simp [inner, Knot.stereoInv_apply]

theorem inner_three (v : ClosedBall 3) :
    (inner v).1 3 = (‖v.val‖ ^ 2 - 1) / (‖v.val‖ ^ 2 + 1) := by
  simp [inner, Knot.stereoInv_apply]

theorem mem_range_inner {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ range inner ↔ x.1 3 ≤ 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [inner_three]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith [v.norm_val_le, norm_nonneg v.val]
  · intro h
    obtain ⟨v, rfl⟩ : x ∈ range Knot.stereoInv := by
      rw [Knot.range_stereoInv]
      exact (h.trans_lt one_pos).ne
    have h1 : (‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 + 1) ≤ 0 := by simpa [Knot.stereoInv_apply] using h
    rw [div_le_iff₀ (by positivity), zero_mul] at h1
    exact ⟨ClosedBall.mk v (by nlinarith [norm_nonneg v]), by simp [inner]⟩

/-- The ball as the outer hemisphere. -/
def outer (v : ClosedBall 3) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  flip (inner v)

theorem outer_injective : Function.Injective outer := fun v w h =>
  inner_injective ((flip_flip (inner v)).symm.trans ((congrArg flip h).trans (flip_flip (inner w))))

theorem outer_of_norm {v : ClosedBall 3} (h : ‖v.val‖ = 1) : outer v = inner v := by
  have h3 := inner_three v
  rw [h] at h3
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [outer, flip]
  linarith

theorem mem_range_outer {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ range outer ↔ 0 ≤ x.1 3 := by
  constructor
  · rintro ⟨v, rfl⟩
    have := mem_range_inner.1 ⟨v, rfl⟩
    simpa [outer, flip] using this
  · intro h
    obtain ⟨v, hv⟩ := (mem_range_inner (x := flip x)).2 (by simpa [flip] using h)
    exact ⟨v, by rw [outer, hv, flip_flip]⟩

/-- In the drum over the upper cap, the boundary of the ball consists of the two ends and the
side. -/
theorem norm_capProdEquiv_eq_one_iff (c : cap 1) (s : Icc (-1 : ℝ) 1) :
    ‖(capProdEquiv (c, s)).val‖ = 1 ↔ c.1.val 2 = (√2)⁻¹ ∨ |(s : ℝ)| = 1 := by
  have h1 := sum_sq_of_norm_eq_one c.2.1
  have h2 : (√2)⁻¹ ≤ c.1.val 2 := by simpa using c.2.2
  have h3 : (0 : ℝ) < (√2)⁻¹ := by positivity
  have h4 := two_mul_inv_sqrt_two_sq
  have h5 : ‖drum (c, s)‖ ≤ 1 ∧ √2 * rho (drum (c, s)) ≤ 1 := max_le_iff.1 (drumGauge_drum_le _)
  have h6 : ‖drum (c, s)‖ = 1 ↔ |(s : ℝ)| = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one,
      ← pow_eq_one_iff_of_nonneg (abs_nonneg (s : ℝ)) two_ne_zero, sq_abs]
    simp only [drum, PiLp.toLp_apply, Matrix.cons_val, Real.norm_eq_abs, sq_abs, mul_pow]
    refine ⟨fun h => mul_right_cancel₀ (b := c.1.val 2 ^ 2) (by nlinarith) (by linarith),
      fun h => ?_⟩
    rw [h, one_mul, h1]
  have h7 : √2 * rho (drum (c, s)) = 1 ↔ c.1.val 2 = (√2)⁻¹ := by
    rw [rho, ← Real.sqrt_mul (by norm_num), Real.sqrt_eq_one,
      ← pow_left_inj₀ (h3.le.trans h2) h3.le two_ne_zero]
    simp only [drum, PiLp.toLp_apply, Matrix.cons_val]
    constructor <;> intro h <;> linarith
  rw [show (capProdEquiv (c, s)).val = push (drum (c, s)) from rfl, norm_push, drumGauge, ← h6,
    ← h7]
  constructor
  · intro h
    rcases max_choice ‖drum (c, s)‖ (√2 * rho (drum (c, s))) with h' | h'
    · exact .inr (h'.symm.trans h)
    · exact .inl (h'.symm.trans h)
  · rintro (h | h)
    · rw [h, max_eq_right h5.1]
    · rw [h, max_eq_left h5.2]

theorem capProdEquiv_zero_two (c : cap 1) :
    (capProdEquiv (c, ⟨0, by norm_num⟩)).val 2 = 0 := by
  show push (drum _) 2 = 0
  simp [push, drum]

/-- The page over `i` of the open book of the 3-sphere is the disc `x₂ = 0`, `x₃ ≥ 0`. -/
theorem mem_page_iff {θ : Circle} (hθ : (θ : ℂ) = Complex.I)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ Knot.OpenBook.page θ ↔ x.1 2 = 0 ∧ 0 ≤ x.1 3 := by
  constructor
  · rintro ⟨r, hr, h⟩
    rw [hθ] at h
    have h2 := congrArg Complex.re h
    have h3 := congrArg Complex.im h
    simp at h2 h3
    exact ⟨h2, h3 ▸ hr⟩
  · rintro ⟨h2, h3⟩
    exact ⟨x.1 3, h3, by rw [hθ]; apply Complex.ext <;> simp [h2]⟩

theorem outer_three_pos_iff (v : ClosedBall 3) : 0 < (outer v).1 3 ↔ ‖v.val‖ ≠ 1 := by
  have h : (outer v).1 3 = (1 - ‖v.val‖ ^ 2) / (‖v.val‖ ^ 2 + 1) := by
    show -(inner v).1 3 = _
    rw [inner_three, ← neg_div, neg_sub]
  rw [h, div_pos_iff_of_pos_right (by positivity), sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
  exact v.norm_val_le.lt_iff_ne

theorem isEmbedding_outer : IsEmbedding outer :=
  ((continuous_flip.comp continuous_inner).isClosedEmbedding outer_injective).isEmbedding

/-- The drum over the upper cap is the ball. -/
def drumHomeo : cap 1 × Icc (-1 : ℝ) 1 ≃ₜ ClosedBall 3 :=
  continuous_capProdEquiv.homeoOfEquivCompactToT2

/-- The complement of the disc bounded by the unknot is the ball with one suture. -/
theorem isSeifertComplement_disc {θ : Circle} (hθ : (θ : ℂ) = Complex.I) :
    IsSeifertComplement ballSutured (sphereOrientation 3) Knot.unknot.toSphere
      (Knot.OpenBook.page θ) inner := by
  let φ (c : cap 1) : Knot.OpenBook.page θ :=
    ⟨outer (capProdEquiv (c, ⟨0, by norm_num⟩)), (mem_page_iff hθ).2 ⟨by
      simp [outer, flip, inner_two, capProdEquiv_zero_two], mem_range_outer.1 ⟨_, rfl⟩⟩⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun c c' h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · exact congrArg Prod.fst (capProdEquiv.injective (outer_injective (congrArg Subtype.val h)))
    · rw [mem_page_iff hθ] at hx
      obtain ⟨v, rfl⟩ := mem_range_outer.2 hx.2
      have hv : v.val 2 = 0 := by
        have h : (inner v).1 2 = 0 := hx.1
        rw [inner_two, div_eq_zero_iff, or_iff_left (by positivity)] at h
        linarith
      refine ⟨(capProdEquiv.symm v).1, Subtype.ext (congrArg outer ?_)⟩
      rw [← capProdEquiv.apply_symm_apply v]
      refine congrArg capProdEquiv (Prod.ext ?_ (Subtype.ext ?_))
      · simp
      · simp [capProdEquiv, pull, hv]
  have hc : Continuous φ := Continuous.subtype_mk
    (isEmbedding_outer.continuous.comp (continuous_capProdEquiv.comp (by fun_prop))) _
  let Φ : cap 1 ≃ₜ Knot.OpenBook.page θ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ) hc
  have hL (c : cap 1) : (Φ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      Knot.unknot.toSphere.carrier ↔ c.1.val 2 = (√2)⁻¹ := by
    have h0 := mem_range_outer.1 ⟨capProdEquiv (c, ⟨0, by norm_num⟩), rfl⟩
    have h2 := ((mem_page_iff hθ).1 (Φ c).2).1
    have h1 := (norm_capProdEquiv_eq_one_iff c ⟨0, by norm_num⟩).trans (or_iff_left (by simp))
    rw [← h1, ← (outer_three_pos_iff (capProdEquiv (c, ⟨0, by norm_num⟩))).not_left,
      Knot.OpenBook.carrier_unknot_toSphere]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h3 := congrArg Complex.im h
      rw [Knot.OpenBook.z₂_im] at h3
      exact h3.not_gt
    · refine Complex.ext ?_ ?_
      · rwa [Knot.OpenBook.z₂_re]
      · rw [Knot.OpenBook.z₂_im]
        exact (not_lt.1 h).antisymm h0
  have hF := Knot.OpenBook.isSeifertSurface_page θ
  refine ⟨Knot.SeifertSurfaceSanity.isSeifertSurface_of_knot hF,
    ⟨(continuous_inner.isClosedEmbedding inner_injective).isEmbedding,
      Knot.contMDiff_stereoInv.comp ClosedBall.contMDiff_val, ?_⟩,
    fun p => outer (drumHomeo (Φ.symm p.1, p.2)), isEmbedding_outer.comp
      (drumHomeo.isEmbedding.comp (Φ.symm.prodCongr (Homeomorph.refl _)).isEmbedding),
    fun x => congrArg Subtype.val (Φ.apply_symm_apply x), ?_, ?_, ?_⟩
  · exact fun v => Orientation.PreservesAt.comp (Knot.preserves_stereoInv v.val)
      (ClosedBall.preserves_val v) (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)
      (ClosedBall.contMDiff_val.mdifferentiable (by simp) _)
  · ext y
    rw [mem_range_inner, mem_compl_iff, ← not_lt, not_iff_not]
    constructor
    · intro h
      obtain ⟨v, rfl⟩ := mem_range_outer.2 h.le
      obtain ⟨⟨c, s⟩, rfl⟩ := capProdEquiv.surjective v
      rw [outer_three_pos_iff, Ne, norm_capProdEquiv_eq_one_iff, not_or] at h
      refine ⟨(Φ c, s), ⟨(hL c).not.2 h.1, (abs_le.2 s.2).lt_of_ne h.2⟩, ?_⟩
      show outer (capProdEquiv (Φ.symm (Φ c), s)) = _
      rw [Φ.symm_apply_apply]
    · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
      obtain ⟨c, rfl⟩ := Φ.surjective x
      show 0 < (outer (capProdEquiv (Φ.symm (Φ c), s))).1 3
      rw [Φ.symm_apply_apply, outer_three_pos_iff, Ne, norm_capProdEquiv_eq_one_iff, not_or]
      exact ⟨(hL c).not.1 hx, hs.ne⟩
  · ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(Φ ⟨c, hc⟩, ⟨1, by norm_num⟩), rfl, ?_⟩
      show outer (capProdEquiv (Φ.symm (Φ ⟨c, hc⟩), _)) = _
      rw [Φ.symm_apply_apply, ← outer_of_norm hc.1]
      exact congrArg outer (ClosedBall.ext (push_drum_top _ _))
    · rintro ⟨⟨x, s⟩, hs, rfl⟩
      obtain ⟨c, rfl⟩ := Φ.surjective x
      obtain rfl : s = ⟨1, by norm_num⟩ := Subtype.ext hs
      refine ⟨c, c.2, ?_⟩
      show _ = outer (capProdEquiv (Φ.symm (Φ c), _))
      rw [Φ.symm_apply_apply, ← outer_of_norm c.2.1]
      exact congrArg outer (ClosedBall.ext (push_drum_top _ _).symm)
  · have key (c : cap 1) : ‖(capProdEquiv (c, ⟨-1, by norm_num⟩)).val‖ = 1 :=
      (norm_capProdEquiv_eq_one_iff _ _).2 (.inr (by simp))
    have hb (c : cap 1) : (capProdEquiv (c, ⟨-1, by norm_num⟩)).val =
        !₂[c.1.val 0, c.1.val 1, -c.1.val 2] := push_drum_bot _ _
    ext y
    constructor
    · rintro ⟨d, hd, rfl⟩
      have hd2 : (√2)⁻¹ ≤ -d.val 2 := by simpa using hd.2
      have hn : ‖(!₂[d.val 0, d.val 1, -d.val 2] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
        norm_eq_one_of_sum_sq (by simpa using sum_sq_of_norm_eq_one hd.1)
      let c : cap 1 := ⟨ClosedBall.mk _ hn.le, by simpa using hn, by simpa using hd2⟩
      refine ⟨(Φ c, ⟨-1, by norm_num⟩), rfl, ?_⟩
      show outer (capProdEquiv (Φ.symm (Φ c), _)) = _
      rw [Φ.symm_apply_apply, outer_of_norm (key c)]
      refine congrArg inner (ClosedBall.ext ((hb c).trans ?_))
      ext i
      fin_cases i <;> simp [c]
    · rintro ⟨⟨x, s⟩, hs, rfl⟩
      obtain ⟨c, rfl⟩ := Φ.surjective x
      obtain rfl : s = ⟨-1, by norm_num⟩ := Subtype.ext hs
      refine ⟨capProdEquiv (c, ⟨-1, by norm_num⟩), ⟨key c, ?_⟩, ?_⟩
      · rw [hb]
        simpa using c.2.2
      · show _ = outer (capProdEquiv (Φ.symm (Φ c), _))
        rw [Φ.symm_apply_apply, outer_of_norm (key c)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {n : ℕ} {L : Knot.Link (𝓡 3) Y n} {F : Set Y} {j : M → Y}

/-- The complement meets the surface in the link. -/
theorem range_inter_eq (h : IsSeifertComplement γ oY L F j) : range j ∩ F = L.carrier := by
  obtain ⟨hF, -, h, hh, h0, hj, -⟩ := h
  rw [hj]
  ext x
  constructor
  · rintro ⟨hx, hxF⟩
    by_contra hL
    exact hx ⟨(⟨x, hxF⟩, ⟨0, by norm_num⟩), ⟨hL, by simp⟩, h0 _⟩
  · intro hx
    have hxF := Knot.SeifertSurfaceSanity.carrier_subset hF hx
    refine ⟨?_, hxF⟩
    rintro ⟨p, ⟨hp, -⟩, hpx⟩
    obtain rfl := hh.injective (hpx.trans (h0 ⟨x, hxF⟩).symm)
    exact hp hx

/-- The disc bounded by the unknot has a complement, which meets the disc in the unknot. -/
theorem exists_complement_disc {θ : Circle} (hθ : (θ : ℂ) = Complex.I) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : Sutured.SuturedManifold o)
      (j : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSeifertComplement γ (sphereOrientation 3) Knot.unknot.toSphere (Knot.OpenBook.page θ) j ∧
        range j ∩ Knot.OpenBook.page θ = Knot.unknot.toSphere.carrier :=
  ⟨ClosedBall 3, _, _, inferInstance, inferInstance, inferInstance, _, ballSutured, inner,
    isSeifertComplement_disc hθ, range_inter_eq (isSeifertComplement_disc hθ)⟩

/-- `R₊` is a copy of the surface. -/
theorem nonempty_homeomorph_rPlus (h : IsSeifertComplement γ oY L F j) :
    Nonempty (γ.rPlus ≃ₜ F) := by
  obtain ⟨-, ⟨hj, -, -⟩, h, hh, -, -, h1, -⟩ := h
  have hg : IsEmbedding fun x : F => h (x, ⟨1, by norm_num⟩) :=
    hh.comp (isEmbedding_prodMkLeft _)
  have hr : j '' γ.rPlus = range fun x : F => h (x, ⟨1, by norm_num⟩) := by
    rw [h1]
    ext y
    constructor
    · rintro ⟨⟨x, s⟩, hs, rfl⟩
      exact ⟨x, congrArg (fun s => h (x, s)) (Subtype.ext hs.symm)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl, rfl⟩
  exact ⟨(hj.homeomorphImage _).trans ((Homeomorph.setCongr hr).trans hg.toHomeomorph.symm)⟩

/-- The ball with one suture is the complement of no surface but discs. -/
theorem isOfType_of_ball {j : ClosedBall 3 → Y} (h : IsSeifertComplement ballSutured oY L F j) :
    Surface.IsOfType F 0 1 0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_rPlus h
  exact Surface.isOfType_closedBall_complex.of_homeomorph ((capDisc 1 (one_pow 2)).symm.trans e)

end

end Published2.SeifertComplementTests
