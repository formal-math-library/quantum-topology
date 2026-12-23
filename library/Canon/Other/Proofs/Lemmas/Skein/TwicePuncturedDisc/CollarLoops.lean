import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CollarModels

/-!
# The standard curves of a torus of the collar

The longitude of a torus of the collar is isotopic to the round circle with vertical framing, its
diagonals to the round circles whose framing turns once, and the meridian of the small torus to a
small upright circle, all beside links outside the inner tube when the torus is small.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- A point over the angle `2πt` at distance `ρ` from the axis. -/
def radialPoint (ρ z : ℝ → ℝ) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((ρ t * cos (2 * π * t), ρ t * sin (2 * π * t)), z t)

lemma axisSq_radialPoint (ρ z : ℝ → ℝ) (t : ℝ) : axisSq (radialPoint ρ z t) = ρ t ^ 2 := by
  simp only [axisSq, radialPoint]
  linear_combination ρ t ^ 2 * sin_sq_add_cos_sq (2 * π * t)

lemma isDiscSpaceLink_radial {ρ z a b : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hz : ContDiff ℝ ∞ z)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (pρ : Periodic ρ 1) (pz : Periodic z 1)
    (pa : Periodic a 1) (pb : Periodic b 1) (mρ : ∀ t, ρ t ∈ Icc (11 / 4 : ℝ) (13 / 4))
    (mz : ∀ t, z t ∈ Ioo (0 : ℝ) 1) (hne : ∀ t, a t ≠ 0 ∨ b t ≠ 0) :
    IsDiscSpaceLink (n := 1) (fun _ => radialPoint ρ z) fun _ => radialPoint a b := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ t => ⟨mem_twicePuncturedDisc.2 ⟨?_, ?_, ?_⟩, mz t⟩,
    fun _ t => ?_, fun _ t => ?_, fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · unfold radialPoint; fun_prop
  · unfold radialPoint; fun_prop
  · show axisSq (radialPoint ρ z t) < 16
    rw [axisSq_radialPoint]; nlinarith [(mρ t).1, (mρ t).2]
  iterate 2
    intro h
    have : axisSq (radialPoint ρ z t) = 4 := by simp [axisSq, h]; norm_num
    rw [axisSq_radialPoint] at this
    nlinarith [(mρ t).1]
  · simp only [radialPoint, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one, pρ t, pz t]
  · simp only [radialPoint, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one, pa t, pb t]
  · have e : ρ s = ρ t := by
      have := congrArg axisSq h
      rw [axisSq_radialPoint, axisSq_radialPoint] at this
      exact (sq_eq_sq₀ (by linarith [(mρ s).1]) (by linarith [(mρ t).1])).1 this
    simp only [radialPoint, Prod.mk.injEq, e] at h
    have h0 : ρ t ≠ 0 := by linarith [(mρ t).1]
    exact exists_int_of_cos_sin (mul_left_cancel₀ h0 h.1.1) (mul_left_cancel₀ h0 h.1.2)
  · have hd : HasDerivAt (radialPoint ρ z) _ t :=
      (((hρ.differentiable (by simp) t).hasDerivAt.mul (hasDerivAt_cos_two_pi_mul t)).prodMk
        ((hρ.differentiable (by simp) t).hasDerivAt.mul (hasDerivAt_sin_two_pi_mul t))).prodMk
          (hz.differentiable (by simp) t).hasDerivAt
    rw [hd.deriv]
    have h0 : ρ t ≠ 0 := by linarith [(mρ t).1]
    refine independent_of_radial (p := (radialPoint ρ z t).1) (k := a t / ρ t) ?_ ?_ fun h => ?_
    · simp only [radialPoint]
      refine ne_of_gt ((show (0 : ℝ) < ρ t ^ 2 * (2 * π) by positivity).trans_eq ?_)
      linear_combination (-(ρ t ^ 2 * (2 * π))) * sin_sq_add_cos_sq (2 * π * t)
    · simp only [radialPoint, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> field_simp
    · simp only [radialPoint, Prod.mk_eq_zero, mul_eq_zero] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rcases hne t with hn | hn
      · have := sin_sq_add_cos_sq (2 * π * t)
        rw [h1.resolve_left hn, h2.resolve_left hn] at this
        norm_num at this
      · exact hn h3

lemma radialPoint_mem_innerTube {ρ z : ℝ → ℝ} {t : ℝ} (h0 : 0 ≤ ρ t)
    (h : (2 * (ρ t - 3)) ^ 2 + (3 * (z t - 1 / 2)) ^ 2 < 1 / 4) :
    radialPoint ρ z t ∈ innerTube := by
  show (2 * (√(axisSq (radialPoint ρ z t)) - 3)) ^ 2 + (3 * ((radialPoint ρ z t).2 - 1 / 2)) ^ 2 <
    1 / 4
  rw [axisSq_radialPoint, sqrt_sq h0]
  exact h

/-! ### The longitude -/

/-- The longitude of the torus of size `r` at stage `v`. -/
def longitudeShape (r v : ℝ) : ℝ → (ℝ × ℝ) × ℝ :=
  radialPoint (fun _ => 3 + (1 - v) * r / 2) fun _ => 1 / 2

/-- Its framing. -/
def longitudeFrame (c v : ℝ) : ℝ → (ℝ × ℝ) × ℝ :=
  radialPoint (fun _ => (1 - v) * c / 2) fun _ => v

lemma isDiscSpaceLink_longitude {r c v : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) (hc : c ≠ 0)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    IsDiscSpaceLink (n := 1) (fun _ => longitudeShape r v) fun _ => longitudeFrame c v :=
  isDiscSpaceLink_radial contDiff_const contDiff_const contDiff_const contDiff_const
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => ⟨by nlinarith [hv.1, hv.2, hr.1], by nlinarith [hv.1, hv.2, hr.1, hr.2]⟩)
    (fun _ => by norm_num) fun _ => by
      rcases eq_or_ne v 0 with rfl | h
      · exact .inl (by simpa using hc)
      · exact .inr h

lemma longitudeShape_mem_innerTube {r v : ℝ} (hr : r ∈ Ico (0 : ℝ) (1 / 2))
    (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) : longitudeShape r v t ∈ innerTube := by
  have h1 : 0 ≤ (1 - v) * r := mul_nonneg (sub_nonneg.2 hv.2) hr.1
  have h2 : (1 - v) * r < 1 / 2 := by nlinarith [hv.1, hr.1, hr.2]
  exact radialPoint_mem_innerTube (by linarith) (by nlinarith)

lemma longitudeShape_zero (r t : ℝ) :
    shellAngle ((2 * π * t, 0), r) = longitudeShape r 0 t ∧
      ∀ c : ℝ, c • shellOut (2 * π * t, 0) = longitudeFrame c 0 t := by
  refine ⟨by simp [shellAngle, shellPoint, longitudeShape, radialPoint], fun c => ?_⟩
  simp [shellOut, longitudeFrame, radialPoint]
  constructor <;> ring

/-- The longitude is the round circle with vertical framing. -/
theorem isIsotopic_longitude {r c : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) (hc : c ≠ 0)
    (h : IsDiscSpaceLink (n := 1) (fun _ t => shellAngle ((2 * π * t, 0), r))
      fun _ t => c • shellOut (2 * π * t, 0))
    (h' : IsDiscSpaceLink (n := 1) (fun _ => roundPoint) fun _ => roundFrame (fun _ =>
        0) fun _ => 1)
    (C : FramedLink discModel (twicePuncturedDisc × openUnitInterval))
    {U : Set (twicePuncturedDisc × openUnitInterval)} (hC : Disjoint C.image U)
    (hU : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, spaceToDisc (longitudeShape r v t) ∈ U)
    (hd : Disjoint h.link.image C.image) (hd' : Disjoint h'.link.image C.image) :
    (h.link.union C hd).IsIsotopic (h'.link.union C hd') := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    (smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => longitudeShape r (smoothTransition p.1) p.2 := by
    unfold longitudeShape radialPoint; fun_prop
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => longitudeFrame c (smoothTransition p.1) p.2 := by
    unfold longitudeFrame radialPoint; fun_prop
  refine h.isIsotopic_union h' (fun _ p => longitudeShape r (smoothTransition p.1) p.2)
    (fun _ p => longitudeFrame c (smoothTransition p.1) p.2) (fun _ => hW) (fun _ => hG)
    (fun u _ => ?_) (fun _ t => ?_) (fun _ t => ?_) C hC
    (fun u _ _ t => hU _ (smoothTransition_mem u) t) hd hd'
  · simp only []
    exact isDiscSpaceLink_longitude hr hc (smoothTransition_mem u)
  · obtain ⟨e1, e2⟩ := longitudeShape_zero r t
    simp only [smoothTransition.zero, e1, e2 c, and_self]
  · simp [smoothTransition.one, longitudeShape, longitudeFrame, roundPoint, roundFrame, radialPoint]

/-! ### The diagonals -/

/-- The diagonal of slope `e` of the torus of size `r` at stage `v`. -/
def diagonalShape (e r v : ℝ) : ℝ → (ℝ × ℝ) × ℝ :=
  radialPoint (fun t => 3 - (1 - v) * r * cos (2 * π * t) / 2)
    fun t => 1 / 2 - e * ((1 - v) * r) * sin (2 * π * t) / 3

/-- The radial part of its framing before turning. -/
def diagonalAcross (c v t : ℝ) : ℝ := -((1 - v) * c / 2 + v) * cos (2 * π * t)

/-- The vertical part of its framing before turning. -/
def diagonalUp (e c v t : ℝ) : ℝ := -e * ((1 - v) * c / 3 + v) * sin (2 * π * t)

/-- Its framing, turned by a half turn when the slope is positive. -/
def diagonalFrame (e c v : ℝ) : ℝ → (ℝ × ℝ) × ℝ :=
  radialPoint
    (fun t => cos ((1 + e) / 2 * π * v) * diagonalAcross c v t -
      sin ((1 + e) / 2 * π * v) * diagonalUp e c v t)
    fun t => sin ((1 + e) / 2 * π * v) * diagonalAcross c v t +
      cos ((1 + e) / 2 * π * v) * diagonalUp e c v t

lemma diagonal_bound {e r v : ℝ} (he : e = 1 ∨ e = -1) (hr : 0 ≤ r) (hv : v ∈ Icc (0 : ℝ) 1)
    (t : ℝ) : (2 * ((3 - (1 - v) * r * cos (2 * π * t) / 2) - 3)) ^ 2 +
        (3 * ((1 / 2 - e * ((1 - v) * r) * sin (2 * π * t) / 3) - 1 / 2)) ^ 2 ≤ r ^ 2 := by
  have hs := sin_sq_add_cos_sq (2 * π * t)
  have he2 : e ^ 2 = 1 := sq_eq_one_iff.2 he
  calc _ = ((1 - v) * r) ^ 2 := by
        linear_combination ((1 - v) * r) ^ 2 * hs + ((1 - v) * r * sin (2 * π * t)) ^ 2 * he2
    _ ≤ r ^ 2 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hv.2) hr)
        (mul_le_of_le_one_left hr (by linarith [hv.1])) 2

lemma isDiscSpaceLink_diagonal {e r c v : ℝ} (he : e = 1 ∨ e = -1) (hr : r ∈ Icc (0 : ℝ) (1 / 2))
    (hc : 0 < c) (hv : v ∈ Icc (0 : ℝ) 1) :
    IsDiscSpaceLink (n := 1) (fun _ => diagonalShape e r v) fun _ => diagonalFrame e c v := by
  refine isDiscSpaceLink_radial ?_ ?_ ?_ ?_ (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_)
    (fun t => ?_) (fun t => ?_) fun t => ?_
  iterate 4 (first | fun_prop | (unfold diagonalAcross diagonalUp; fun_prop))
  iterate 4
    simp only [diagonalAcross, diagonalUp, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]
  · have hb := (diagonal_bound he hr.1 hv t).trans (pow_le_pow_left₀ hr.1 hr.2 2)
    constructor <;> nlinarith
  · have hb := (diagonal_bound he hr.1 hv t).trans (pow_le_pow_left₀ hr.1 hr.2 2)
    constructor <;> nlinarith
  · by_contra h
    rw [not_or, not_not, not_not] at h
    obtain ⟨h1, h2⟩ := h
    have e1 := sin_sq_add_cos_sq ((1 + e) / 2 * π * v)
    set α := (1 + e) / 2 * π * v
    have hA : diagonalAcross c v t = 0 := by
      linear_combination cos α * h1 + sin α * h2 - diagonalAcross c v t * e1
    have hB : diagonalUp e c v t = 0 := by
      linear_combination (-sin α) * h1 + cos α * h2 - diagonalUp e c v t * e1
    have hm : ∀ k : ℝ, 0 < k → (1 - v) * c / k + v ≠ 0 := fun k hk => by
      rcases eq_or_lt_of_le hv.1 with rfl | h0
      · simp only [sub_zero, one_mul, add_zero]; positivity
      · have := mul_nonneg (sub_nonneg.2 hv.2) hc.le
        positivity
    have hC := (mul_eq_zero.1 hA).resolve_left (neg_ne_zero.2 (hm 2 two_pos))
    have hS := (mul_eq_zero.1 hB).resolve_left
      (mul_ne_zero (by rcases he with rfl | rfl <;> norm_num) (hm 3 three_pos))
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hC, hS] at this
    norm_num at this

lemma diagonalShape_mem_innerTube {e r v : ℝ} (he : e = 1 ∨ e = -1)
    (hr : r ∈ Ico (0 : ℝ) (1 / 2)) (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    diagonalShape e r v t ∈ innerTube := by
  have hb : r ^ 2 < 1 / 4 := by nlinarith [hr.1, hr.2]
  refine radialPoint_mem_innerTube ?_ ((diagonal_bound he hr.1 hv t).trans_lt hb)
  nlinarith [diagonal_bound he hr.1 hv t]

lemma diagonalShape_zero {e : ℝ} (he : e = 1 ∨ e = -1) (r t : ℝ) :
    shellAngle ((2 * π * t, π + e * (2 * π * t)), r) = diagonalShape e r 0 t ∧
      ∀ c : ℝ, c • shellOut (2 * π * t, π + e * (2 * π * t)) = diagonalFrame e c 0 t := by
  have hc : cos (π + e * (2 * π * t)) = -cos (2 * π * t) := by
    rcases he with rfl | rfl <;> simp [cos_add]
  have hs : sin (π + e * (2 * π * t)) = -(e * sin (2 * π * t)) := by
    rcases he with rfl | rfl <;> simp [sin_add]
  refine ⟨?_, fun c => ?_⟩
  · simp [shellAngle, shellPoint, diagonalShape, radialPoint, hc, hs]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | ring1 | exact Or.inl (by ring1)
  · simp [shellOut, diagonalFrame, diagonalAcross, diagonalUp, radialPoint, hc, hs]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring

/-- A diagonal is the round circle whose framing makes one turn, in the sense of its slope. -/
theorem isIsotopic_diagonal {e r c : ℝ} (he : e = 1 ∨ e = -1) (hr : r ∈ Icc (0 : ℝ) (1 / 2))
    (hc : 0 < c)
    (h : IsDiscSpaceLink (n := 1) (fun _ t => shellAngle ((2 * π * t, π + e * (2 * π * t)), r))
      fun _ t => c • shellOut (2 * π * t, π + e * (2 * π * t)))
    (h' : IsDiscSpaceLink (n := 1) (fun _ => roundPoint)
      fun _ => roundFrame (fun s => e * cos (2 * π * s)) fun s => sin (2 * π * s))
    (C : FramedLink discModel (twicePuncturedDisc × openUnitInterval))
    {U : Set (twicePuncturedDisc × openUnitInterval)} (hC : Disjoint C.image U)
    (hU : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, spaceToDisc (diagonalShape e r v t) ∈ U)
    (hd : Disjoint h.link.image C.image) (hd' : Disjoint h'.link.image C.image) :
    (h.link.union C hd).IsIsotopic (h'.link.union C hd') := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    (smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => diagonalShape e r (smoothTransition p.1) p.2 := by
    unfold diagonalShape radialPoint; fun_prop
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => diagonalFrame e c (smoothTransition p.1) p.2 := by
    unfold diagonalFrame diagonalAcross diagonalUp radialPoint; fun_prop
  refine h.isIsotopic_union h' (fun _ p => diagonalShape e r (smoothTransition p.1) p.2)
    (fun _ p => diagonalFrame e c (smoothTransition p.1) p.2) (fun _ => hW) (fun _ => hG)
    (fun u _ => ?_) (fun _ t => ?_) (fun _ t => ?_) C hC
    (fun u _ _ t => hU _ (smoothTransition_mem u) t) hd hd'
  · simp only []
    exact isDiscSpaceLink_diagonal he hr hc (smoothTransition_mem u)
  · obtain ⟨e1, e2⟩ := diagonalShape_zero he r t
    simp only [smoothTransition.zero, e1, e2 c, and_self]
  · rcases he with rfl | rfl <;>
      simp [smoothTransition.one, diagonalShape, diagonalFrame, diagonalAcross, diagonalUp,
        roundPoint, roundFrame, radialPoint]

/-! ### The meridian of the small torus -/

/-- The radius of the small circle. -/
def spotRadius : ℝ := 1 / 20 / √2

lemma spotRadius_mem : spotRadius ∈ Ioo (0 : ℝ) (1 / 20) := by
  have h : (1 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨by unfold spotRadius; positivity, div_lt_self (by norm_num) h⟩

/-- The meridian of the torus of size `1/4` at stage `v`. -/
def meridianShape (v t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((3 + ((1 - v) / 8 + v * spotRadius) * cos (2 * π * t), 0),
    1 / 2 + ((1 - v) / 12 + v * spotRadius) * sin (2 * π * t))

/-- Its framing. -/
def meridianFrame (v t : ℝ) : (ℝ × ℝ) × ℝ :=
  (((1 - v) / 4 * cos (2 * π * t), -(v / 20)), (1 - v) / 6 * sin (2 * π * t))

lemma meridianShape_mem_innerTube {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    meridianShape v t ∈ innerTube := by
  obtain ⟨l0, l1⟩ := spotRadius_mem
  have hm : 0 ≤ (1 - v) / 8 + v * spotRadius ∧ (1 - v) / 8 + v * spotRadius ≤ 1 / 8 := by
    constructor <;> nlinarith [hv.1, hv.2]
  have hn : 0 ≤ (1 - v) / 12 + v * spotRadius ∧ (1 - v) / 12 + v * spotRadius ≤ 1 / 12 := by
    constructor <;> nlinarith [hv.1, hv.2]
  set m := (1 - v) / 8 + v * spotRadius with hm'
  set n := (1 - v) / 12 + v * spotRadius with hn'
  have hC : |cos (2 * π * t)| ≤ 1 := abs_cos_le_one _
  rw [abs_le] at hC
  have hpos : 0 ≤ 3 + m * cos (2 * π * t) := by nlinarith
  show (2 * (√(axisSq (meridianShape v t)) - 3)) ^ 2 + (3 * ((meridianShape v t).2 - 1 / 2)) ^ 2 <
    1 / 4
  rw [show axisSq (meridianShape v t) = (3 + m * cos (2 * π * t)) ^ 2 by
      simp [axisSq, meridianShape, hm'], sqrt_sq hpos]
  simp only [meridianShape, ← hn']
  have e := sin_sq_add_cos_sq (2 * π * t)
  nlinarith [mul_le_mul hm.2 hm.2 hm.1 (by norm_num), mul_le_mul hn.2 hn.2 hn.1 (by norm_num),
    sq_nonneg (sin (2 * π * t)), sq_nonneg (cos (2 * π * t))]

lemma isDiscSpaceLink_meridian {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    IsDiscSpaceLink (n := 1) (fun _ => meridianShape v) fun _ => meridianFrame v := by
  obtain ⟨l0, l1⟩ := spotRadius_mem
  have hm : 0 < (1 - v) / 8 + v * spotRadius := by
    rcases eq_or_lt_of_le hv.1 with rfl | h0
    · norm_num
    · nlinarith [mul_pos h0 l0, hv.2]
  have hn : 0 < (1 - v) / 12 + v * spotRadius := by
    rcases eq_or_lt_of_le hv.1 with rfl | h0
    · norm_num
    · nlinarith [mul_pos h0 l0, hv.2]
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ t => innerTube_subset (meridianShape_mem_innerTube hv t),
    fun _ t => ?_, fun _ t => ?_, fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · unfold meridianShape; fun_prop
  · unfold meridianFrame; fun_prop
  · simp only [meridianShape, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]
  · simp only [meridianFrame, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]
  · simp only [meridianShape, Prod.mk.injEq, add_right_inj, and_true] at h
    exact exists_int_of_cos_sin (mul_left_cancel₀ hm.ne' h.1) (mul_left_cancel₀ hn.ne' h.2)
  · have hd : HasDerivAt (meridianShape v) _ t :=
      ((((hasDerivAt_cos_two_pi_mul t).const_mul _).const_add 3).prodMk
        (hasDerivAt_const t (0 : ℝ))).prodMk
          (((hasDerivAt_sin_two_pi_mul t).const_mul _).const_add (1 / 2))
    rw [hd.deriv, LinearIndependent.pair_iff]
    intro a b hab
    simp only [meridianFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at hab
    obtain ⟨⟨h1, h2⟩, h3⟩ := hab
    have e := sin_sq_add_cos_sq (2 * π * t)
    set C := cos (2 * π * t)
    set S := sin (2 * π * t)
    have hb : b = 0 := by
      rcases eq_or_ne v 0 with rfl | hv0
      · have key : b * (C ^ 2 / 48 + S ^ 2 / 48) = 0 := by
          linear_combination (C / 12) * h1 + (S / 8) * h3
        refine (mul_eq_zero.1 key).resolve_right ?_
        rw [← add_div, add_comm, e]; norm_num
      · simpa [hv0] using h2
    subst hb
    refine ⟨?_, rfl⟩
    have hpi := two_pi_pos.ne'
    have hS : a * S = 0 := by
      refine (mul_eq_zero.1 (show (a * S) * (((1 - v) / 8 + v * spotRadius) * (2 * π)) = 0 by
        linear_combination (-1 : ℝ) * h1)).resolve_right (mul_ne_zero hm.ne' hpi)
    have hC : a * C = 0 := by
      refine (mul_eq_zero.1 (show (a * C) * (((1 - v) / 12 + v * spotRadius) * (2 * π)) = 0 by
        linear_combination h3)).resolve_right (mul_ne_zero hn.ne' hpi)
    linear_combination S * hS + C * hC - a * e

lemma meridianShape_zero (t : ℝ) :
    shellAngle ((0, 2 * π * t), 1 / 4) = meridianShape 0 t ∧
      (1 / 2 : ℝ) • shellOut (0, 2 * π * t) = meridianFrame 0 t := by
  simp [shellAngle, shellPoint, meridianShape, shellOut, meridianFrame]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-- The meridian of the small torus is a small upright circle. -/
theorem isIsotopic_meridian
    (h : IsDiscSpaceLink (n := 1) (fun _ t => shellAngle ((0, 2 * π * t), 1 / 4))
      fun _ t => (1 / 2 : ℝ) • shellOut (0, 2 * π * t))
    (h' : IsDiscSpaceLink (n := 1) (fun _ => meridianShape 1) fun _ => meridianFrame 1)
    (C : FramedLink discModel (twicePuncturedDisc × openUnitInterval))
    (hC : Disjoint C.image innerPart)
    (hd : Disjoint h.link.image C.image) (hd' : Disjoint h'.link.image C.image) :
    (h.link.union C hd).IsIsotopic (h'.link.union C hd') := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    (smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => meridianShape (smoothTransition p.1) p.2 := by
    unfold meridianShape; fun_prop
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => meridianFrame (smoothTransition p.1) p.2 := by
    unfold meridianFrame; fun_prop
  refine h.isIsotopic_union h' (fun _ p => meridianShape (smoothTransition p.1) p.2)
    (fun _ p => meridianFrame (smoothTransition p.1) p.2) (fun _ => hW) (fun _ => hG)
    (fun u _ => ?_) (fun _ t => ?_) (fun _ t => ?_) C hC
    (fun u _ _ t => mem_image_of_mem _ (meridianShape_mem_innerTube (smoothTransition_mem u) t))
    hd hd'
  · simp only []
    exact isDiscSpaceLink_meridian (smoothTransition_mem u)
  · obtain ⟨e1, e2⟩ := meridianShape_zero t
    simp only [smoothTransition.zero, e1, e2, and_self]
  · simp [smoothTransition.one]

end Canon.Skein.TwicePuncturedDisc

end
