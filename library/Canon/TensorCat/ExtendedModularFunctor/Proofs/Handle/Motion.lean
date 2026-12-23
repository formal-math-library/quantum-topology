/-
The defining functions of the space of a handle and the moving of its top.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Ambient
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Profile
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# The defining functions of a handle

On the ambient manifold of a handle the square of the height and the function
`1/4 - w² + cutoff ‖v‖²` are smooth functions; the space of the handle is where the second is
nonpositive and the first at most `1`.  The moving of the top is a smooth family of maps of the
ambient manifold along which the second function decreases at each of its zeros.

## Main definitions

* `HandleSite.footSq`, `HandleSite.feet`: the squared radius about the feet and its cutoff.
* `HandleSite.heightSq`, `HandleSite.level`, `HandleSite.space`: the functions and the space.
* `HandleSite.move`: the moving of the top.
-/

open scoped Manifold ContDiff
open Set Function Filter Metric Topology BordismB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The radial moving of the plane. -/
def radialShift (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  moveRadial φ (‖v‖ ^ 2) • v

/-- The radial moving is smooth. -/
theorem contDiff_radialShift :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => radialShift p.1 p.2 :=
  (contDiff_moveRadial.comp (contDiff_fst.prodMk (contDiff_snd.norm_sq ℝ))).smul contDiff_snd

/-- The radial moving is a smooth map of the product manifold. -/
theorem contMDiff_radialShift : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 2) => radialShift p.1 p.2 :=
  contDiff_radialShift.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

/-- The moved height is a smooth map of the product manifold. -/
theorem contMDiff_moveHeight : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
    fun p : ℝ × ℝ => moveHeight p.1 p.2 :=
  contDiff_moveHeight.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

/-- The squared radius after the radial moving. -/
theorem norm_radialShift_sq (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖radialShift φ v‖ ^ 2 = moveRadial φ (‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 := by
  rw [radialShift, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The radial moving keeps the disc of radius `1/2`. -/
theorem norm_radialShift_lt {φ : ℝ} (hφ : |φ| ≤ 1 / 8) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ < 1 / 2) : ‖radialShift φ v‖ < 1 / 2 := by
  have h := moveRadial_sq_mul_lt hφ (sq_nonneg ‖v‖)
    (by nlinarith [norm_nonneg v] : ‖v‖ ^ 2 < 1 / 4)
  rw [← norm_radialShift_sq] at h
  nlinarith [norm_nonneg (radialShift φ v)]

/-- From the radius `2/5` nothing moves radially. -/
theorem radialShift_of_ge (φ : ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : 1 / 8 ≤ ‖v‖ ^ 2) :
    radialShift φ v = v := by
  rw [radialShift, moveRadial_of_ge φ hv, one_smul]

/-- The moved height keeps the sign. -/
theorem moveHeight_sign {φ w : ℝ} (hφ : |φ| ≤ 1 / 8) (hw : |w| < 2) :
    (w < 0 → moveHeight φ w < 0) ∧ (0 < w → 0 < moveHeight φ w) := by
  obtain ⟨h, -⟩ := moveHeight_factor_pos hφ hw
  exact ⟨fun hn => mul_neg_of_neg_of_pos hn h, fun hp => mul_pos hp h⟩

namespace HandleSite

variable (K : HandleSite)

/-- The squared radius about the feet, `1` away from them. -/
def footSq : K.surface.carrier → ℝ :=
  Function.extend (K.disc false) (fun v => ‖v‖ ^ 2)
    (Function.extend (K.disc true) (fun v => ‖v‖ ^ 2) fun _ => 1)

/-- The squared radius at a point of a foot. -/
@[simp]
theorem footSq_disc (c : Bool) (v : EuclideanSpace ℝ (Fin 2)) :
    K.footSq (K.disc c v) = ‖v‖ ^ 2 := by
  cases c
  · exact (K.isOpenEmbedding_disc false).injective.extend_apply _ _ _
  · rw [footSq, extend_apply' _ _ _ fun ⟨u, hu⟩ =>
      disjoint_left.1 K.disjoint_range ⟨u, hu⟩ ⟨v, rfl⟩]
    exact (K.isOpenEmbedding_disc true).injective.extend_apply _ _ _

/-- Away from the feet the squared radius is `1`. -/
theorem footSq_of_notMem {x : K.surface.carrier} (hx : ∀ c, x ∉ range (K.disc c)) :
    K.footSq x = 1 := by
  rw [footSq, extend_apply' _ _ _ (hx false), extend_apply' _ _ _ (hx true)]

/-- The squared radius is not negative. -/
theorem footSq_nonneg (x : K.surface.carrier) : 0 ≤ K.footSq x := by
  by_cases h : ∃ c, x ∈ range (K.disc c)
  · obtain ⟨c, v, rfl⟩ := h
    rw [footSq_disc]
    exact sq_nonneg _
  · rw [K.footSq_of_notMem (not_exists.1 h)]
    norm_num

/-- The cutoff about the feet. -/
def feet (x : K.surface.carrier) : ℝ :=
  cutoff (K.footSq x)

/-- A property of the points of the feet near their centres, and of the other points, is one of
all points. -/
theorem near_or_far (x : K.surface.carrier) :
    (∃ c, ∃ v, ‖v‖ < 1 / 2 ∧ K.disc c v = x) ∨
      ∀ᶠ y in 𝓝 x, ∀ c v, K.disc c v = y → 1 / 8 ≤ ‖v‖ ^ 2 := by
  by_cases h : ∃ c, x ∈ K.disc c '' closedBall 0 (2 / 5)
  · obtain ⟨c, v, hv, rfl⟩ := h
    exact Or.inl ⟨c, v, (mem_closedBall_zero_iff.1 hv).trans_lt (by norm_num), rfl⟩
  · refine Or.inr ?_
    have hcl : IsClosed (⋃ c, K.disc c '' closedBall 0 (2 / 5)) :=
      isClosed_iUnion_of_finite fun c => ((isCompact_closedBall _ _).image
        (K.isOpenEmbedding_disc c).continuous).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds (by simpa using h)] with y hy c v hv
    by_contra hlt
    refine hy (mem_iUnion.2 ⟨c, v, mem_closedBall_zero_iff.2 ?_, hv⟩)
    nlinarith [norm_nonneg v]

/-- The cutoff about the feet is smooth. -/
theorem contMDiff_feet : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ K.feet := by
  intro x
  rcases K.near_or_far x with ⟨c, v, hv, rfl⟩ | h
  · refine (K.smooth c v (mem_ball_zero_iff.2 hv)).contMDiffAt_comp_iff.1 ?_
    have he : K.feet ∘ K.disc c = fun u => cutoff (‖u‖ ^ 2) :=
      funext fun u => congrArg cutoff (K.footSq_disc c u)
    rw [he]
    exact ((contDiff_cutoff.comp (contDiff_id.norm_sq ℝ)).contMDiff) v
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    by_cases hr : ∃ c, y ∈ range (K.disc c)
    · obtain ⟨c, v, rfl⟩ := hr
      rw [feet, footSq_disc, cutoff_of_ge (hy c v rfl)]
    · rw [feet, K.footSq_of_notMem (not_exists.1 hr), cutoff_of_ge (by norm_num)]

/-- The radial moving about the feet. -/
def slide (φ : ℝ) : K.surface.carrier → K.surface.carrier :=
  Function.extend (K.disc false) (K.disc false ∘ radialShift φ)
    (Function.extend (K.disc true) (K.disc true ∘ radialShift φ) id)

/-- The moving at a point of a foot. -/
@[simp]
theorem slide_disc (φ : ℝ) (c : Bool) (v : EuclideanSpace ℝ (Fin 2)) :
    K.slide φ (K.disc c v) = K.disc c (radialShift φ v) := by
  cases c
  · exact (K.isOpenEmbedding_disc false).injective.extend_apply _ _ _
  · rw [slide, extend_apply' _ _ _ fun ⟨u, hu⟩ =>
      disjoint_left.1 K.disjoint_range ⟨u, hu⟩ ⟨v, rfl⟩]
    exact (K.isOpenEmbedding_disc true).injective.extend_apply _ _ _

/-- Away from the feet nothing moves radially. -/
theorem slide_of_notMem (φ : ℝ) {x : K.surface.carrier} (hx : ∀ c, x ∉ range (K.disc c)) :
    K.slide φ x = x := by
  rw [slide, extend_apply' _ _ _ (hx false), extend_apply' _ _ _ (hx true), id]

/-- Where the squared radius is at least `1/8` nothing moves radially. -/
theorem slide_of_ge (φ : ℝ) {x : K.surface.carrier} (hx : 1 / 8 ≤ K.footSq x) :
    K.slide φ x = x := by
  by_cases h : ∃ c, x ∈ range (K.disc c)
  · obtain ⟨c, v, rfl⟩ := h
    rw [slide_disc, radialShift_of_ge φ (K.footSq_disc c v ▸ hx)]
  · exact K.slide_of_notMem φ (not_exists.1 h)

/-- The squared radius after the moving. -/
theorem footSq_slide (φ : ℝ) (x : K.surface.carrier) :
    K.footSq (K.slide φ x) = moveRadial φ (K.footSq x) ^ 2 * K.footSq x := by
  by_cases h : ∃ c, x ∈ range (K.disc c)
  · obtain ⟨c, v, rfl⟩ := h
    rw [slide_disc, footSq_disc, footSq_disc, norm_radialShift_sq]
  · rw [K.slide_of_notMem φ (not_exists.1 h), K.footSq_of_notMem (not_exists.1 h),
      moveRadial_of_ge φ (by norm_num)]
    norm_num

/-- The moving about the feet is smooth in the time and the point. -/
theorem contMDiff_slide : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun p : ℝ × K.surface.carrier => K.slide (pushTime p.1) p.2 := by
  rintro ⟨s, x⟩
  rcases K.near_or_far x with ⟨c, v, hv, rfl⟩ | h
  · refine (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap
      (K.smooth c v (mem_ball_zero_iff.2 hv))).contMDiffAt_comp_iff.1 ?_
    have he : (fun p : ℝ × K.surface.carrier => K.slide (pushTime p.1) p.2) ∘
        Prod.map (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) (K.disc c) =
        K.disc c ∘ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => radialShift (pushTime q.1) q.2 :=
      funext fun q => K.slide_disc _ c q.2
    rw [he]
    refine (K.smooth c _ (mem_ball_zero_iff.2
      (norm_radialShift_lt (abs_pushTime_le s) hv))).contMDiffAt.comp (s, v) ?_
    exact (contMDiff_radialShift.comp
      ((contDiff_pushTime.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) (s, v)
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually h] with p hp
    by_cases hr : ∃ c, p.2 ∈ range (K.disc c)
    · obtain ⟨c, v, hv⟩ := hr
      rw [← hv, slide_disc, radialShift_of_ge _ (hp c v hv)]
    · exact K.slide_of_notMem _ (not_exists.1 hr)

/-- The squared radius at the place in the slab of a point of the tube. -/
theorem footSq_sideMap (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    K.footSq (K.sideMap p).2 = ‖p.2‖ ^ 2 := by
  by_cases h : p.1 < 0
  · rw [K.sideMap_of_neg h, footSq_disc]
  · rw [sideMap, if_neg h, footSq_disc, LinearIsometryEquiv.norm_map]

/-- The square of the height on the ambient manifold. -/
def heightSq : K.Ambient → ℝ :=
  K.lift (fun p => p.1 ^ 2) fun p => p.1 ^ 2

private theorem agree_heightSq : K.Agree (fun p => p.1 ^ 2) fun p => p.1 ^ 2 := fun p _ _ => by
  show p.1 ^ 2 = (K.sideMap p).1 ^ 2
  rw [sideMap_fst, neg_sq, sq_abs]

/-- The defining function of the space of the handle. -/
def level : K.Ambient → ℝ :=
  K.lift (fun p => 1 / 4 - p.1 ^ 2 + cutoff (‖p.2‖ ^ 2)) fun p => 1 / 4 - p.1 ^ 2 + K.feet p.2

private theorem agree_level : K.Agree (fun p => 1 / 4 - p.1 ^ 2 + cutoff (‖p.2‖ ^ 2))
    fun p => 1 / 4 - p.1 ^ 2 + K.feet p.2 := fun p _ _ => by
  show 1 / 4 - p.1 ^ 2 + cutoff (‖p.2‖ ^ 2) =
    1 / 4 - (K.sideMap p).1 ^ 2 + cutoff (K.footSq (K.sideMap p).2)
  rw [sideMap_fst, neg_sq, sq_abs, footSq_sideMap]

/-- The space of the handle. -/
def space : Set K.Ambient :=
  {z | K.level z ≤ 0 ∧ K.heightSq z ≤ 1}

/-- The square of the height in the slab. -/
theorem heightSq_slabMap {p : ℝ × K.surface.carrier} (hp : p ∈ K.slabDomain) :
    K.heightSq (K.slabMap p) = p.1 ^ 2 :=
  K.lift_slabMap K.agree_heightSq hp

/-- The square of the height in the tube. -/
theorem heightSq_tubeMap {p : ℝ × EuclideanSpace ℝ (Fin 2)} (hp : p ∈ tubeDomain) :
    K.heightSq (K.tubeMap p) = p.1 ^ 2 :=
  K.lift_tubeMap hp

/-- The defining function in the slab. -/
theorem level_slabMap {p : ℝ × K.surface.carrier} (hp : p ∈ K.slabDomain) :
    K.level (K.slabMap p) = 1 / 4 - p.1 ^ 2 + cutoff (K.footSq p.2) :=
  K.lift_slabMap K.agree_level hp

/-- The defining function in the tube. -/
theorem level_tubeMap {p : ℝ × EuclideanSpace ℝ (Fin 2)} (hp : p ∈ tubeDomain) :
    K.level (K.tubeMap p) = 1 / 4 - p.1 ^ 2 + cutoff (‖p.2‖ ^ 2) :=
  K.lift_tubeMap hp

/-- The square of the height is smooth. -/
theorem contMDiff_heightSq : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ K.heightSq :=
  K.contMDiff_lift K.agree_heightSq
    ((contDiff_id.pow 2).contMDiff.comp contMDiff_fst).contMDiffOn
    ((contDiff_id.pow 2).contMDiff.comp contMDiff_fst).contMDiffOn

/-- The defining function is smooth. -/
theorem contMDiff_level : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ K.level := by
  refine K.contMDiff_lift K.agree_level ?_ ?_
  · exact ((contMDiff_const.sub ((contDiff_id.pow 2).contMDiff.comp contMDiff_fst)).add
      ((contDiff_cutoff.comp (contDiff_id.norm_sq ℝ)).contMDiff.comp contMDiff_snd)).contMDiffOn
  · exact ((contMDiff_const.sub ((contDiff_id.pow 2).contMDiff.comp contMDiff_fst)).add
      (K.contMDiff_feet.comp contMDiff_snd)).contMDiffOn

/-- The moving of the top. -/
def move (p : ℝ × K.Ambient) : K.Ambient :=
  K.lift (fun u => K.tubeMap (moveHeight (pushTime p.1) u.1, radialShift (pushTime p.1) u.2))
    (fun u => K.slabMap (moveHeight (pushTime p.1) u.1, K.slide (pushTime p.1) u.2)) p.2

/-- The moved points of the tube are in the tube. -/
theorem moved_mem_tubeDomain (s : ℝ) {u : ℝ × EuclideanSpace ℝ (Fin 2)} (hu : u ∈ tubeDomain) :
    (moveHeight (pushTime s) u.1, radialShift (pushTime s) u.2) ∈ tubeDomain :=
  ⟨(moveHeight_factor_pos (abs_pushTime_le s) hu.1).2,
    norm_radialShift_lt (abs_pushTime_le s) hu.2⟩

/-- The moved points of the slab are in the slab. -/
theorem moved_mem_slabDomain (s : ℝ) {u : ℝ × K.surface.carrier} (hu : u ∈ K.slabDomain) :
    (moveHeight (pushTime s) u.1, K.slide (pushTime s) u.2) ∈ K.slabDomain := by
  obtain ⟨h1, h2⟩ : -2 < u.1 ∧ u.1 < 0 := hu
  have hw : |u.1| < 2 := by rw [abs_lt]; exact ⟨h1, by linarith⟩
  exact ⟨(abs_lt.1 (moveHeight_factor_pos (abs_pushTime_le s) hw).2).1,
    (moveHeight_sign (abs_pushTime_le s) hw).1 h2⟩

private theorem agree_move (s : ℝ) : K.Agree
    (fun u => K.tubeMap (moveHeight (pushTime s) u.1, radialShift (pushTime s) u.2))
    fun u => K.slabMap (moveHeight (pushTime s) u.1, K.slide (pushTime s) u.2) := by
  intro u hu h0
  have hs := moveHeight_sign (abs_pushTime_le s) hu.1
  show K.tubeMap (moveHeight (pushTime s) u.1, radialShift (pushTime s) u.2) =
    K.slabMap (moveHeight (pushTime s) (K.sideMap u).1, K.slide (pushTime s) (K.sideMap u).2)
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [K.tubeMap_eq_slabMap (moved_mem_tubeDomain s hu) (hs.1 h).ne, K.sideMap_of_neg h,
      K.sideMap_of_neg (hs.1 h), slide_disc]
  · rw [K.tubeMap_eq_slabMap (moved_mem_tubeDomain s hu) (hs.2 h).ne', K.sideMap_of_pos h,
      K.sideMap_of_pos (hs.2 h), slide_disc, moveHeight_neg]
    simp only [radialShift, map_smul, LinearIsometryEquiv.norm_map]

/-- The moving in the slab. -/
theorem move_slabMap (s : ℝ) {u : ℝ × K.surface.carrier} (hu : u ∈ K.slabDomain) :
    K.move (s, K.slabMap u) =
      K.slabMap (moveHeight (pushTime s) u.1, K.slide (pushTime s) u.2) :=
  K.lift_slabMap (K.agree_move s) hu

/-- The moving in the tube. -/
theorem move_tubeMap (s : ℝ) {u : ℝ × EuclideanSpace ℝ (Fin 2)} (hu : u ∈ tubeDomain) :
    K.move (s, K.tubeMap u) =
      K.tubeMap (moveHeight (pushTime s) u.1, radialShift (pushTime s) u.2) :=
  K.lift_tubeMap hu

private theorem contMDiffAt_move_slab (s : ℝ) {u : ℝ × K.surface.carrier}
    (hu : u ∈ K.slabDomain) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓡∂ (2 + 1)) ∞
      (fun q : ℝ × ℝ × K.surface.carrier => K.move (q.1, K.slabMap q.2)) (s, u) := by
  let M : ℝ × ℝ × K.surface.carrier → ℝ × K.surface.carrier := fun q =>
    (moveHeight (pushTime q.1) q.2.1, K.slide (pushTime q.1) q.2.2)
  have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × K.surface.carrier => ((pushTime q.1, q.2.1) : ℝ × ℝ)) :=
    (contDiff_pushTime.contMDiff.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_snd)
  have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × ℝ × K.surface.carrier => ((q.1, q.2.2) : ℝ × K.surface.carrier)) :=
    contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) 𝓘(ℝ, ℝ) ∞
      ((fun p : ℝ × ℝ => moveHeight p.1 p.2) ∘
        fun q : ℝ × ℝ × K.surface.carrier => ((pushTime q.1, q.2.1) : ℝ × ℝ)) :=
    contMDiff_moveHeight.comp h₁
  have hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓡 2) ∞
      ((fun p : ℝ × K.surface.carrier => K.slide (pushTime p.1) p.2) ∘
        fun q : ℝ × ℝ × K.surface.carrier => ((q.1, q.2.2) : ℝ × K.surface.carrier)) :=
    ContMDiff.comp (I' := 𝓘(ℝ, ℝ).prod (𝓡 2)) K.contMDiff_slide h₂
  have hin : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ M :=
    hA.prodMk hB
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓡∂ (2 + 1)) ∞
      (K.slabMap ∘ M) (s, u) :=
    ContMDiffAt.comp (g := K.slabMap) (f := M) (s, u)
      ((K.slabMap_regular (p := M (s, u)) (K.moved_mem_slabDomain s hu)).1.contMDiffAt)
      hin.contMDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (K.isOpen_slabDomain.mem_nhds hu)] with q hq
  exact K.move_slabMap q.1 hq

private theorem contMDiffAt_move_tube (s : ℝ) {u : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ tubeDomain) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓡∂ (2 + 1)) ∞
      (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => K.move (q.1, K.tubeMap q.2)) (s, u) := by
  let M : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) := fun q =>
    (moveHeight (pushTime q.1) q.2.1, radialShift (pushTime q.1) q.2.2)
  have hin : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ M :=
    (contMDiff_moveHeight.comp
      ((contDiff_pushTime.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_radialShift.comp
        ((contDiff_pushTime.contMDiff.comp contMDiff_fst).prodMk
          (contMDiff_snd.comp contMDiff_snd)))
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓡∂ (2 + 1)) ∞
      (K.tubeMap ∘ M) (s, u) :=
    ContMDiffAt.comp (s, u) (K.tubeMap_regular (moved_mem_tubeDomain s hu)).1.contMDiffAt
      hin.contMDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (isOpen_tubeDomain.mem_nhds hu)] with q hq
  exact K.move_tubeMap q.1 hq

/-- The moving is smooth. -/
theorem contMDiff_move :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) ∞ K.move := by
  rintro ⟨s, z⟩
  have hid : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) s :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s
  rcases K.exists_eq z with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact (hid.prodMap (K.slabMap_regular hu).1).contMDiffAt_comp_iff.1
      (K.contMDiffAt_move_slab s hu)
  · exact (hid.prodMap (K.tubeMap_regular hu).1).contMDiffAt_comp_iff.1
      (K.contMDiffAt_move_tube s hu)

/-- Nothing moves at time `0`. -/
theorem move_zero (z : K.Ambient) : K.move (0, z) = z := by
  have h0 : pushTime 0 = 0 := pushTime_of_abs_le (by norm_num)
  rcases K.exists_eq z with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [K.move_slabMap 0 hu, h0, moveHeight_zero]
    congr 1
    refine Prod.ext rfl ?_
    by_cases h : ∃ c, u.2 ∈ range (K.disc c)
    · obtain ⟨c, v, hv⟩ := h
      rw [← hv, slide_disc, radialShift, moveRadial_zero, one_smul]
    · exact K.slide_of_notMem 0 (not_exists.1 h)
  · rw [K.move_tubeMap 0 hu, h0, moveHeight_zero, radialShift, moveRadial_zero, one_smul]

/-- The moving at small times in the readings: the height and the squared radius. -/
theorem exists_level_move (z : K.Ambient) : ∃ w m, |w| < 2 ∧ 0 ≤ m ∧ K.heightSq z = w ^ 2 ∧
    K.level z = 1 / 4 - w ^ 2 + cutoff m ∧
    ∀ s, K.heightSq (K.move (s, z)) = moveHeight (pushTime s) w ^ 2 ∧
      K.level (K.move (s, z)) = 1 / 4 - moveHeight (pushTime s) w ^ 2 +
        cutoff (moveRadial (pushTime s) m ^ 2 * m) := by
  rcases K.exists_eq z with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · refine ⟨u.1, K.footSq u.2, ?_, K.footSq_nonneg _, K.heightSq_slabMap hu,
      K.level_slabMap hu, fun s => ?_⟩
    · obtain ⟨h1, h2⟩ : -2 < u.1 ∧ u.1 < 0 := hu
      exact abs_lt.2 ⟨h1, by linarith⟩
    · rw [K.move_slabMap s hu, K.heightSq_slabMap (K.moved_mem_slabDomain s hu),
        K.level_slabMap (K.moved_mem_slabDomain s hu), footSq_slide]
      exact ⟨rfl, rfl⟩
  · refine ⟨u.1, ‖u.2‖ ^ 2, hu.1, sq_nonneg _, K.heightSq_tubeMap hu, K.level_tubeMap hu,
      fun s => ?_⟩
    rw [K.move_tubeMap s hu, K.heightSq_tubeMap (moved_mem_tubeDomain s hu),
      K.level_tubeMap (moved_mem_tubeDomain s hu), norm_radialShift_sq]
    exact ⟨rfl, rfl⟩

/-- At its zeros the defining function decreases along the moving. -/
theorem exists_hasDerivAt_level_move {z : K.Ambient} (hz : K.level z = 0) :
    ∃ d < (0 : ℝ), HasDerivAt (fun s => K.level (K.move (s, z))) d 0 := by
  obtain ⟨w, m, hw, -, -, hl, hmove⟩ := K.exists_level_move z
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_move_neg hw (hl ▸ hz)
  refine ⟨d, hd, hd'.congr_of_eventuallyEq ?_⟩
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
    (show |(0 : ℝ)| < 1 / 16 by norm_num)] with s hs
  rw [(hmove s).2, pushTime_of_abs_le (le_of_lt (show |s| < 1 / 16 from hs))]

/-- Near the top the moved height is less than `3/4` in absolute value. -/
theorem heightSq_move_lt {z : K.Ambient} (hz : K.level z = 0) (s : ℝ) :
    K.heightSq (K.move (s, z)) < 9 / 16 := by
  obtain ⟨w, m, -, -, -, hl, hmove⟩ := K.exists_level_move z
  rw [(hmove s).1]
  have hK := (cutoff_mem m).2
  have hw : w ^ 2 ≤ 1 / 4 := by linarith [hl.symm.trans hz]
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_pushTime_le s)
  have hη : 0 ≤ heightWeight w ∧ heightWeight w ≤ 2 := by
    constructor <;> simp only [heightWeight] <;> nlinarith [sq_nonneg w]
  have hf : (1 + pushTime s * heightWeight w) ^ 2 ≤ 25 / 16 := by
    have h3 : -(1 / 4) ≤ pushTime s * heightWeight w := by nlinarith
    have h4 : pushTime s * heightWeight w ≤ 1 / 4 := by nlinarith
    nlinarith
  calc moveHeight (pushTime s) w ^ 2 = w ^ 2 * (1 + pushTime s * heightWeight w) ^ 2 := by
        rw [moveHeight, mul_pow]
    _ ≤ 1 / 4 * (25 / 16) := by gcongr
    _ < 9 / 16 := by norm_num

/-- The space of the handle is compact. -/
theorem isCompact_space : IsCompact K.space := by
  let Cs : Set (ℝ × K.surface.carrier) := Icc (-1) (-(1 / 8)) ×ˢ univ
  let Ct : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Icc (-1) 1 ×ˢ closedBall 0 (2 / 5)
  have hCs : ∀ u ∈ Cs, u ∈ K.slabDomain := by
    rintro u ⟨⟨h1, h2⟩, -⟩
    exact ⟨by linarith, by linarith⟩
  have hCt : ∀ u ∈ Ct, u ∈ tubeDomain := by
    rintro u ⟨⟨h1, h2⟩, h3⟩
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩,
      (mem_closedBall_zero_iff.1 h3).trans_lt (by norm_num)⟩
  have hc : IsCompact (K.slabMap '' Cs ∪ K.tubeMap '' Ct) :=
    ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn fun u hu =>
      (K.slabMap_regular (hCs u hu)).1.contMDiffAt.continuousAt.continuousWithinAt).union
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn fun u hu =>
      (K.tubeMap_regular (hCt u hu)).1.contMDiffAt.continuousAt.continuousWithinAt)
  have hcl : IsClosed K.space :=
    (isClosed_le K.contMDiff_level.continuous continuous_const).inter
      (isClosed_le K.contMDiff_heightSq.continuous continuous_const)
  refine hc.of_isClosed_subset hcl ?_
  rintro z ⟨hl, hh⟩
  have hsmall : ∀ {m : ℝ}, m < 1 / 8 → ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = m →
      v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 / 5) := fun hm v hv => by
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg v]
  rcases K.exists_eq z with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [K.level_slabMap hu] at hl
    rw [K.heightSq_slabMap hu] at hh
    obtain ⟨h1, h2⟩ : -2 < u.1 ∧ u.1 < 0 := hu
    have hlow : -1 ≤ u.1 := by nlinarith
    rcases le_or_gt u.1 (-(1 / 8)) with h | h
    · exact Or.inl ⟨u, ⟨⟨hlow, h⟩, trivial⟩, rfl⟩
    have hm : K.footSq u.2 < 1 / 8 := lt_of_not_ge fun hm => by
      rw [cutoff_of_ge hm] at hl
      nlinarith
    obtain ⟨c, v, hv⟩ : ∃ c, u.2 ∈ range (K.disc c) := by
      by_contra hr
      rw [K.footSq_of_notMem (not_exists.1 hr)] at hm
      norm_num at hm
    rw [← hv, footSq_disc] at hm
    cases c
    · have ht : (u.1, v) ∈ Ct := ⟨⟨hlow, by linarith⟩, hsmall hm v rfl⟩
      refine Or.inr ⟨(u.1, v), ht, ?_⟩
      rw [K.tubeMap_eq_slabMap (hCt _ ht) h2.ne, K.sideMap_of_neg h2, hv]
    · have ht : (-u.1, flip.symm v) ∈ Ct :=
        ⟨⟨by linarith, by linarith⟩, hsmall hm _ (by rw [LinearIsometryEquiv.norm_map])⟩
      have hp : (0 : ℝ) < -u.1 := by linarith
      refine Or.inr ⟨(-u.1, flip.symm v), ht, ?_⟩
      rw [K.tubeMap_eq_slabMap (hCt _ ht) hp.ne', K.sideMap_of_pos hp, neg_neg,
        LinearIsometryEquiv.apply_symm_apply, hv]
  · rw [K.level_tubeMap hu] at hl
    rw [K.heightSq_tubeMap hu] at hh
    have hw : -1 ≤ u.1 ∧ u.1 ≤ 1 := by constructor <;> nlinarith
    rcases lt_or_ge (‖u.2‖ ^ 2) (1 / 8) with hm | hm
    · exact Or.inr ⟨u, ⟨hw, hsmall hm _ rfl⟩, rfl⟩
    rw [cutoff_of_ge hm] at hl
    have hne : u.1 ≠ 0 := by rintro h; rw [h] at hl; norm_num at hl
    refine Or.inl ⟨K.sideMap u, ⟨?_, trivial⟩, (K.tubeMap_eq_slabMap hu hne).symm⟩
    show (K.sideMap u).1 ∈ Icc (-1 : ℝ) (-(1 / 8))
    rw [sideMap_fst]
    have ha : |u.1| ≤ 1 := abs_le.2 hw
    constructor <;> nlinarith [abs_nonneg u.1, sq_abs u.1]

end HandleSite

end BordismPresentation.ModularFunctor

end
