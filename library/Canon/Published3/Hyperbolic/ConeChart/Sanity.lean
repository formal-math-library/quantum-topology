/-
Tests for hyperbolic cones in cylindrical coordinates.
-/
import Canon.Published3.Hyperbolic.ConeChart
import Canon.Lemmas.Hyperbolic.ConeAngle
import Canon.Lemmas.Hyperbolic.ConeHolonomy

/-!
# Tests for hyperbolic cones in cylindrical coordinates

* The cone manifolds of the library are the metric spaces with a ball of hyperbolic space about each
  smooth point and a hyperbolic cone about each singular point.
* Points with the same image differ by a rotation through a multiple of the cone angle.
* The model cone of any cone angle, and hyperbolic space about a geodesic, with the cone angle `2π`.
* The cone angle is determined by the metric; hyperbolic space has no other one.
-/

namespace Published3.ConeChartSanity

open Real Set Metric Published3.Hyperbolic _root_.Hyperbolic _root_.Hyperbolic.ConeModel

universe u

variable {Y : Type u} [MetricSpace Y] {Sing : Set Y} {α ε : ℝ} {y : Y} {P : ℝ × ℝ × ℝ → Y}

/-! ### The coordinates of the ball -/

/-- The distance of a point of the model cone from the centre. -/
theorem rawDist_center (α : ℝ) {p : ℝ × ℝ × ℝ} (hp : 0 ≤ p.1) :
    rawDist α (conePoint α p) (0, 0) = arcosh (cosh p.1 * cosh p.2.2) := by
  have h := norm_conePolar_fst α hp p.2.1 p.2.2
  rw [rawDist, coshDist_axis_right, sub_zero, mul_comm]
  exact congrArg (fun r => arcosh (cosh r * cosh p.2.2)) h

/-- The coordinates of a ball are those of the points of the model cone at a smaller distance from
the centre. -/
theorem mem_coordinateBall_iff (α : ℝ) (hε : 0 < ε) {p : ℝ × ℝ × ℝ} :
    p ∈ coordinateBall ε ↔ 0 ≤ p.1 ∧ rawDist α (conePoint α p) (0, 0) < ε := by
  refine and_congr_right fun hp => ?_
  rw [rawDist_center α hp, ← arcosh_lt_arcosh (mul_pos (cosh_pos _) (cosh_pos _)) (cosh_pos _),
    arcosh_cosh hε.le]

/-- The centre has coordinates in the ball. -/
theorem zero_mem_coordinateBall (hε : 0 < ε) : ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ coordinateBall ε :=
  ⟨le_rfl, by simpa using hε.ne'⟩

/-- The centre of the model cone. -/
theorem conePoint_zero (α : ℝ) : conePoint α (0, 0, 0) = (0, 0) := by
  simp [conePoint]

/-- Every point of the model cone has cylindrical coordinates. -/
theorem exists_conePoint_eq (hα : 0 < α) (c : ℂ × ℝ) : ∃ p, 0 ≤ p.1 ∧ conePoint α p = c :=
  let ⟨θ, hθ⟩ := exists_conePolar_eq hα c
  ⟨(‖c.1‖, θ, c.2), norm_nonneg _, hθ⟩

/-- Only the values at the coordinates of the ball matter. -/
theorem congr {Q : ℝ × ℝ × ℝ → Y} (h : IsConeChart Sing α y ε P)
    (hPQ : EqOn P Q (coordinateBall ε)) : IsConeChart Sing α y ε Q := by
  obtain ⟨hα, hε, hy, himg, hd, hS⟩ := h
  refine ⟨hα, hε, (hPQ (zero_mem_coordinateBall hε)).symm.trans hy, hPQ.image_eq.symm.trans himg,
    fun p hp q hq => ?_, fun p hp => ?_⟩
  · rw [← hPQ hp, ← hPQ hq]
    exact hd p hp q hq
  · rw [← hPQ hp]
    exact hS p hp

/-! ### Examples -/

/-- A space with coordinates in the model cone of cone angle `α` is a hyperbolic cone. -/
theorem isConeChart_of_coords (hα : 0 < α) (hε : 0 < ε) (e : ℂ × ℝ → Y)
    (he : Function.Surjective e) (hd : ∀ a b, dist (e a) (e b) = rawDist α a b) :
    IsConeChart (e '' {c | c.1 = 0}) α (e (0, 0)) ε fun p => e (conePoint α p) := by
  refine ⟨hα, hε, congrArg e (conePoint_zero α), Set.ext fun x => ⟨?_, fun hx => ?_⟩,
    fun _ _ _ _ => hd _ _, fun p _ => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ball, hd]
    exact ((mem_coordinateBall_iff α hε).1 hp).2
  · obtain ⟨c, rfl⟩ := he x
    obtain ⟨p, hp, rfl⟩ := exists_conePoint_eq hα c
    rw [mem_ball, hd] at hx
    exact ⟨p, (mem_coordinateBall_iff α hε).2 ⟨hp, hx⟩, rfl⟩
  · refine Iff.trans ⟨?_, fun h => ⟨_, h, rfl⟩⟩ (conePolar_fst_eq_zero_iff α p.1 p.2.1 p.2.2)
    rintro ⟨c, hc, h⟩
    have h0 : rawDist α c (conePoint α p) = 0 := by rw [← hd, h, dist_self]
    exact (rawDist_eq_zero_iff hα).1 h0 ▸ hc

/-- **The model cone** of cone angle `α`. -/
theorem isConeChart_coneSpace [hα : Fact (0 < α)] (hε : 0 < ε) :
    IsConeChart (ConeSpace.axis α) α (ConeSpace.ofCoords α (0, 0)) ε
      fun p => ConeSpace.ofCoords α (conePoint α p) := by
  have h := isConeChart_of_coords hα.out hε (ConeSpace.ofCoords α) (fun p => ⟨p, rfl⟩)
    fun _ _ => rfl
  rwa [show ConeSpace.ofCoords α '' {c | c.1 = 0} = ConeSpace.axis α from image_id _] at h

/-- **Hyperbolic space** about its vertical geodesic is a hyperbolic cone with the cone angle `2π`.
The point with the cylindrical coordinates `(r, θ, ζ)` is
`(exp ζ tanh r exp (iθ), exp ζ / cosh r)`. -/
theorem isConeChart_upperHalfSpace (hε : 0 < ε) :
    IsConeChart {p : UpperHalfSpace | p.z = 0} (2 * π) (.mk 0 1 one_pos) ε fun p =>
      .mk ((exp p.2.2 * tanh p.1 : ℝ) * Complex.exp (p.2.1 * Complex.I)) (exp p.2.2 / cosh p.1)
        (div_pos (exp_pos _) (cosh_pos _)) := by
  have h := isConeChart_of_coords two_pi_pos hε fermi fermi_surjective dist_fermi
  have hS : fermi '' {c | c.1 = 0} = {p : UpperHalfSpace | p.z = 0} := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (fermi_z_eq_zero_iff c).2 hc
    · intro hx
      obtain ⟨c, rfl⟩ := fermi_surjective x
      exact ⟨c, (fermi_z_eq_zero_iff c).1 hx, rfl⟩
  have h0 : fermi (0, 0) = .mk 0 1 one_pos := by
    apply UpperHalfSpace.ext <;> simp [fermi, fermiPolar]
  rw [hS, h0] at h
  refine congr h fun p hp => ?_
  have h1 := norm_conePolar_fst (2 * π) hp.1 p.2.1 p.2.2
  change fermi (conePolar (2 * π) p.1 p.2.1 p.2.2) = _
  apply UpperHalfSpace.ext
  · rw [fermi, fermiPolar_z, h1]
    change _ = ((exp p.2.2 * tanh p.1 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I)
    rcases eq_or_ne p.1 0 with h0 | h0
    · simp [h0]
    have h2 := Complex.norm_mul_exp_arg_mul_I (conePolar (2 * π) p.1 p.2.1 p.2.2).1
    rw [h1] at h2
    congr 1
    refine (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) h2).trans ?_
    rw [mul_div_cancel_left₀ _ two_pi_pos.ne']
  · rw [fermi, fermiPolar_t, h1]
    rfl

/-! ### Properties -/

/-- Adding the cone angle to `θ` gives the same point. -/
theorem apply_add_angle (h : IsConeChart Sing α y ε P) {r θ ζ : ℝ}
    (hp : (r, θ, ζ) ∈ coordinateBall ε) : P (r, θ + α, ζ) = P (r, θ, ζ) := by
  refine dist_eq_zero.1 ((h.2.2.2.2.1 (r, θ + α, ζ) hp (r, θ, ζ) hp).trans ?_)
  rw [show conePoint α (r, θ + α, ζ) = conePoint α (r, θ, ζ) from
    conePolar_add h.1.ne' r θ ζ]
  exact rawDist_self α _

/-- Two points of the coordinates off the axis have the same image exactly when they differ by a
rotation through a multiple of the cone angle. -/
theorem apply_eq_apply_iff (h : IsConeChart Sing α y ε P) {r θ ζ r' θ' ζ' : ℝ}
    (hp : (r, θ, ζ) ∈ coordinateBall ε) (hq : (r', θ', ζ') ∈ coordinateBall ε) (hr : r ≠ 0) :
    P (r, θ, ζ) = P (r', θ', ζ') ↔ r = r' ∧ ζ = ζ' ∧ ∃ k : ℤ, θ = θ' + k * α := by
  have hα := h.1
  rw [← dist_eq_zero, h.2.2.2.2.1 _ hp _ hq]
  refine (rawDist_eq_zero_iff hα).trans ⟨fun he => ?_, ?_⟩
  · obtain rfl : r = r' := (norm_conePolar_fst α hp.1 θ ζ).symm.trans
      ((congrArg (fun c : ℂ × ℝ => ‖c.1‖) he).trans (norm_conePolar_fst α hq.1 θ' ζ'))
    refine ⟨rfl, congrArg Prod.snd he, ?_⟩
    have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) (congrArg Prod.fst he)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨k, ?_⟩
    have h3 : 2 * π * θ / α = 2 * π * θ' / α + k * (2 * π) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (hk.trans (by push_cast; ring)))
    field_simp at h3
    rw [h3, mul_comm]
  · rintro ⟨rfl, rfl, k, rfl⟩
    refine Prod.ext (congrArg ((r : ℂ) * ·) (Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩)) rfl
    have hα' := Complex.ofReal_ne_zero.2 hα.ne'
    push_cast
    field_simp

/-- Two coordinates have the same image exactly when they give the same point of the model cone. -/
theorem apply_eq_apply_iff_conePoint (h : IsConeChart Sing α y ε P) {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ coordinateBall ε) (hq : q ∈ coordinateBall ε) :
    P p = P q ↔ conePoint α p = conePoint α q := by
  rw [← dist_eq_zero, h.2.2.2.2.1 _ hp _ hq]
  exact rawDist_eq_zero_iff h.1

/-- A cone chart of the library, which maps the ball to the model cone, gives coordinates. -/
theorem exists_isConeChart (hα : 0 < α) (hy : y ∈ Sing) (h : HasConeChart Y Sing α y) :
    ∃ ε P, IsConeChart Sing α y ε P := by
  classical
  obtain ⟨ε, hε, ψ, hS, hiso, himg⟩ := h
  have hyε := mem_ball_self (x := y) hε
  have hinj : ∀ a ∈ ball y ε, ∀ b ∈ ball y ε, ψ a = ψ b → a = b := fun a ha b hb hab =>
    dist_eq_zero.1 (by rw [← hiso a ha b hb, hab, rawDist_self])
  set T : ℂ × ℝ → ℂ × ℝ := fun c => (c.1, (ψ y).2 + c.2)
  have hT : ∀ a b, rawDist α (T a) (T b) = rawDist α a b := fun a b => by
    simp only [T, rawDist, coshDist, add_sub_add_left_eq_sub]
  have hTy : T (0, 0) = ψ y := Prod.ext ((hS y hyε).2 hy).symm (add_zero _)
  have hex : ∀ p ∈ coordinateBall ε, ∃ a ∈ ball y ε, ψ a = T (conePoint α p) := fun p hp => by
    have h1 := ((mem_coordinateBall_iff α hε).1 hp).2
    rw [← hT, hTy, rawDist_comm] at h1
    exact himg.ge h1
  set Q : ℝ × ℝ × ℝ → Y := fun p =>
    if h : ∃ a ∈ ball y ε, ψ a = T (conePoint α p) then h.choose else y with hQ
  have hQ' : ∀ p ∈ coordinateBall ε, Q p ∈ ball y ε ∧ ψ (Q p) = T (conePoint α p) := fun p hp => by
    simp only [hQ, dif_pos (hex p hp)]
    exact (hex p hp).choose_spec
  have h0 := hQ' _ (zero_mem_coordinateBall hε)
  refine ⟨ε, Q, hα, hε, hinj _ h0.1 _ hyε ?_, ?_, fun p hp q hq => ?_, fun p hp => ?_⟩
  · rw [h0.2, conePoint_zero, hTy]
  · refine Subset.antisymm (image_subset_iff.2 fun p hp => (hQ' p hp).1) fun x hx => ?_
    obtain ⟨p, hp, hpx⟩ := exists_conePoint_eq hα ((ψ x).1, (ψ x).2 - (ψ y).2)
    have hTx : T (conePoint α p) = ψ x := by
      rw [hpx]
      exact Prod.ext rfl (add_sub_cancel _ _)
    have hpε : p ∈ coordinateBall ε := by
      refine (mem_coordinateBall_iff α hε).2 ⟨hp, ?_⟩
      rw [← hT, hTx, hTy, hiso x hx y hyε]
      exact hx
    exact ⟨p, hpε, hinj _ (hQ' p hpε).1 _ hx ((hQ' p hpε).2.trans hTx)⟩
  · rw [← hiso _ (hQ' p hp).1 _ (hQ' q hq).1, (hQ' p hp).2, (hQ' q hq).2]
    exact hT _ _
  · rw [← hS _ (hQ' p hp).1, (hQ' p hp).2]
    exact conePolar_fst_eq_zero_iff α p.1 p.2.1 p.2.2

/-- Conversely, coordinates give a map of the ball to the model cone. -/
theorem hasConeChart (h : IsConeChart Sing α y ε P) : HasConeChart Y Sing α y := by
  have hε := h.2.1
  set f := Function.invFunOn P (coordinateBall ε)
  have hf : ∀ x ∈ ball y ε, f x ∈ coordinateBall ε ∧ P (f x) = x := fun x hx =>
    Function.invFunOn_pos (h.2.2.2.1.ge hx)
  have hfP : ∀ p ∈ coordinateBall ε, conePoint α (f (P p)) = conePoint α p := fun p hp => by
    have h1 := hf (P p) (h.2.2.2.1.le ⟨p, hp, rfl⟩)
    exact (apply_eq_apply_iff_conePoint h h1.1 hp).1 h1.2
  have hfy : conePoint α (f y) = (0, 0) := by
    have h1 := hfP _ (zero_mem_coordinateBall hε)
    rwa [h.2.2.1, conePoint_zero] at h1
  refine ⟨ε, hε, fun x => conePoint α (f x), fun x hx => ?_, fun a ha b hb => ?_, ?_⟩
  · have h1 := h.2.2.2.2.2 _ (hf x hx).1
    rw [(hf x hx).2] at h1
    exact (conePolar_fst_eq_zero_iff α _ _ _).trans h1.symm
  · exact (h.2.2.2.2.1 _ (hf a ha).1 _ (hf b hb).1).symm.trans (by rw [(hf a ha).2, (hf b hb).2])
  · change _ = {c | rawDist α (conePoint α (f y)) c < ε}
    rw [← h.2.2.2.1, hfy, image_image]
    ext c
    constructor
    · rintro ⟨p, hp, rfl⟩
      change rawDist α (0, 0) (conePoint α (f (P p))) < ε
      rw [hfP p hp, rawDist_comm]
      exact ((mem_coordinateBall_iff α hε).1 hp).2
    · intro hc
      obtain ⟨p, hp, rfl⟩ := exists_conePoint_eq h.1 c
      have hp' := (mem_coordinateBall_iff α hε).2 ⟨hp, (rawDist_comm _ _ _).trans_lt hc⟩
      exact ⟨p, hp', hfP p hp'⟩

/-- **Cone manifolds.**  A metric space is a hyperbolic cone manifold exactly when each smooth point
has a ball isometric to a ball of hyperbolic space and each singular point a ball that is a
hyperbolic cone. -/
theorem isConeManifold_iff {β : Y → ℝ} :
    IsConeManifold Y Sing β ↔ (∀ y, y ∉ Sing → HasSmoothChart Y y) ∧
      ∀ y, y ∈ Sing → ∃ ε P, IsConeChart Sing (β y) y ε P :=
  and_congr_right fun _ => forall₂_congr fun _ hy => ⟨fun h => exists_isConeChart h.1 hy h.2,
    fun ⟨_, _, h⟩ => ⟨h.1, hasConeChart h⟩⟩

/-- The centre lies in the singular locus. -/
theorem center_mem (h : IsConeChart Sing α y ε P) : y ∈ Sing := by
  rw [← h.2.2.1, h.2.2.2.2.2 _ (zero_mem_coordinateBall h.2.1)]

/-- The cone angle is determined by the metric and the singular locus. -/
theorem angle_unique {β δ : ℝ} {Q : ℝ × ℝ × ℝ → Y} (h : IsConeChart Sing α y ε P)
    (h' : IsConeChart Sing β y δ Q) : α = β :=
  eq_of_coneCharts h.1 h'.1 (center_mem h) (hasConeChart h) (hasConeChart h')

/-- The cone angle of hyperbolic space about its vertical geodesic is `2π` and no other number. -/
theorem angle_eq_two_pi {P : ℝ × ℝ × ℝ → UpperHalfSpace}
    (h : IsConeChart {p : UpperHalfSpace | p.z = 0} α (.mk 0 1 one_pos) ε P) : α = 2 * π :=
  angle_unique h (isConeChart_upperHalfSpace one_pos)

end Published3.ConeChartSanity
