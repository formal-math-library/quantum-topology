import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Shells

/-!
# Legs of coupons and their joining to arcs

Continuous families of framed arcs with continuous velocities can be turned round, and joined when
points, framings and velocities agree at the junction. A leg runs inside a flattened square from
the centre to a place on one of the two horizontal sides, where it arrives at right angles with a
given speed and framing.

## Main definitions

* `Canon.Skein.RibbonLevel.TimedArc`: families of framed arcs.
* `Canon.Skein.RibbonLevel.TimedArc.join`, `Canon.Skein.RibbonLevel.TimedArc.reverse`.
* `Canon.Skein.RibbonLevel.LegData.arc`: legs.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

/-- A continuous family of framed arcs, each differentiable with the given velocity. -/
structure TimedArc (A : Type*) [TopologicalSpace A] where
  /-- Points and framing vectors. -/
  curve : A → ℝ → Point × Point
  /-- Velocities. -/
  velocity : A → ℝ → Point
  continuous_curve : ContinuousOn (fun p : A × ℝ => curve p.1 p.2) (univ ×ˢ Icc 0 1)
  continuous_velocity : ContinuousOn (fun p : A × ℝ => velocity p.1 p.2) (univ ×ˢ Icc 0 1)
  hasDerivWithinAt : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun u => (curve a u).1) (velocity a t) (Icc 0 1) t

namespace TimedArc

variable {A : Type*} [TopologicalSpace A]

lemma derivWithin_eq (f : TimedArc A) (a : A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun u => (f.curve a u).1) (Icc 0 1) t = f.velocity a t :=
  (f.hasDerivWithinAt a t ht).derivWithin (uniqueDiffOn_Icc one_pos t ht)

lemma mapsTo_one_sub : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) :=
  fun _ ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The arcs run backwards. -/
@[simps]
def reverse (f : TimedArc A) : TimedArc A where
  curve a t := f.curve a (1 - t)
  velocity a t := -f.velocity a (1 - t)
  continuous_curve := f.continuous_curve.comp
    (f := fun p : A × ℝ => (p.1, 1 - p.2)) (by fun_prop) fun p hp => ⟨hp.1, mapsTo_one_sub hp.2⟩
  continuous_velocity := (f.continuous_velocity.comp
    (f := fun p : A × ℝ => (p.1, 1 - p.2)) (by fun_prop)
      fun p hp => ⟨hp.1, mapsTo_one_sub hp.2⟩).neg
  hasDerivWithinAt a t ht := by
    have h := (f.hasDerivWithinAt a (1 - t) (mapsTo_one_sub ht)).scomp t
      ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_sub 1) mapsTo_one_sub
    simpa [Function.comp_def] using h

variable (f g : TimedArc A)

/-- The first arcs followed by the second ones, each at double speed. -/
def joinCurve (a : A) (t : ℝ) : Point × Point :=
  if t ≤ 1 / 2 then f.curve a (2 * t) else g.curve a (2 * t - 1)

/-- The velocities of the joined arcs. -/
def joinVelocity (a : A) (t : ℝ) : Point :=
  if t ≤ 1 / 2 then (2 : ℝ) • f.velocity a (2 * t) else (2 : ℝ) • g.velocity a (2 * t - 1)

variable {f g}

lemma joinCurve_of_le (a : A) {t : ℝ} (ht : t ≤ 1 / 2) :
    joinCurve f g a t = f.curve a (2 * t) := if_pos ht

lemma joinCurve_of_ge (h : ∀ a, f.curve a 1 = g.curve a 0) (a : A) {t : ℝ} (ht : 1 / 2 ≤ t) :
    joinCurve f g a t = g.curve a (2 * t - 1) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [joinCurve, h]
  · exact if_neg (not_le.2 hlt)

lemma joinVelocity_of_le (a : A) {t : ℝ} (ht : t ≤ 1 / 2) :
    joinVelocity f g a t = (2 : ℝ) • f.velocity a (2 * t) := if_pos ht

lemma joinVelocity_of_ge (h : ∀ a, f.velocity a 1 = g.velocity a 0) (a : A) {t : ℝ}
    (ht : 1 / 2 ≤ t) : joinVelocity f g a t = (2 : ℝ) • g.velocity a (2 * t - 1) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [joinVelocity, h]
  · exact if_neg (not_le.2 hlt)

lemma continuousOn_of_halves {X : Type*} [TopologicalSpace X] {F : A → ℝ → X}
    {F₁ F₂ : A → ℝ → X} (h₁ : ContinuousOn (fun p : A × ℝ => F₁ p.1 p.2) (univ ×ˢ Icc 0 1))
    (h₂ : ContinuousOn (fun p : A × ℝ => F₂ p.1 p.2) (univ ×ˢ Icc 0 1))
    (e₁ : ∀ a t, t ≤ 1 / 2 → F a t = F₁ a (2 * t))
    (e₂ : ∀ a t, 1 / 2 ≤ t → F a t = F₂ a (2 * t - 1)) :
    ContinuousOn (fun p : A × ℝ => F p.1 p.2) (univ ×ˢ Icc 0 1) := by
  have hsplit : (univ : Set A) ×ˢ Icc (0 : ℝ) 1 =
      univ ×ˢ Icc 0 (1 / 2) ∪ univ ×ˢ Icc (1 / 2) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hsplit]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod isClosed_Icc)
    (isClosed_univ.prod isClosed_Icc)
  · refine (h₁.comp (f := fun p : A × ℝ => (p.1, 2 * p.2)) (by fun_prop) fun p hp => ?_).congr
      fun p hp => e₁ _ _ hp.2.2
    exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  · refine (h₂.comp (f := fun p : A × ℝ => (p.1, 2 * p.2 - 1)) (by fun_prop) fun p hp => ?_).congr
      fun p hp => e₂ _ _ hp.2.1
    exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩

/-- Two families joined where they agree. -/
def join (f g : TimedArc A) (h : ∀ a, f.curve a 1 = g.curve a 0)
    (hv : ∀ a, f.velocity a 1 = g.velocity a 0) : TimedArc A where
  curve := joinCurve f g
  velocity := joinVelocity f g
  continuous_curve := continuousOn_of_halves f.continuous_curve g.continuous_curve
    (fun a _ => joinCurve_of_le a) fun a _ => joinCurve_of_ge h a
  continuous_velocity := continuousOn_of_halves
    (F₁ := fun a t => (2 : ℝ) • f.velocity a t) (F₂ := fun a t => (2 : ℝ) • g.velocity a t)
    (f.continuous_velocity.const_smul (2 : ℝ)) (g.continuous_velocity.const_smul (2 : ℝ))
    (fun a _ => joinVelocity_of_le a) fun a _ => joinVelocity_of_ge hv a
  hasDerivWithinAt a t ht := by
    rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 : ℝ) / 2 ≤ 1 by norm_num)]
    refine HasDerivWithinAt.union ?_ ?_
    · rcases le_or_gt t (1 / 2) with hle | hgt
      · rw [joinVelocity_of_le a hle]
        have hm : MapsTo (fun u : ℝ => 2 * u) (Icc 0 (1 / 2)) (Icc 0 1) :=
          fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact ((f.hasDerivWithinAt a (2 * t) ⟨by linarith [ht.1], by linarith⟩).scomp t
          (by simpa using (hasDerivWithinAt_id t (Icc (0 : ℝ) (1 / 2))).const_mul (2 : ℝ)) hm).congr
          (fun u hu => by simp [joinCurve_of_le a hu.2]) (by simp [joinCurve_of_le a hle])
      · exact HasFDerivWithinAt.of_notMem_closure
          (by rw [closure_Icc]; exact fun hmem => not_le.2 hgt hmem.2)
    · rcases lt_or_ge t (1 / 2) with hlt | hge
      · exact HasFDerivWithinAt.of_notMem_closure
          (by rw [closure_Icc]; exact fun hmem => not_le.2 hlt hmem.1)
      · rw [joinVelocity_of_ge hv a hge]
        have hm : MapsTo (fun u : ℝ => 2 * u - 1) (Icc (1 / 2) 1) (Icc 0 1) :=
          fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact ((g.hasDerivWithinAt a (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩).scomp t
          (by simpa using
            ((hasDerivWithinAt_id t (Icc (1 / 2 : ℝ) 1)).const_mul (2 : ℝ)).sub_const 1)
            hm).congr
          (fun u hu => by simp [joinCurve_of_ge h a hu.1]) (by simp [joinCurve_of_ge h a hge])

end TimedArc

/-- The height in the square at which a leg is, as its parameter runs from the centre to the
side, so that it arrives with the speed `k`. -/
def legTime (k τ : ℝ) : ℝ := τ / (k + (1 - k) * τ)

/-- The derivative of `legTime`. -/
def legRate (k τ : ℝ) : ℝ := k / (k + (1 - k) * τ) ^ 2

lemma legDenom_pos {k τ : ℝ} (hk : 0 < k) (hτ : τ ∈ Icc (0 : ℝ) 1) : 0 < k + (1 - k) * τ := by
  rcases eq_or_lt_of_le hτ.2 with rfl | h
  · linarith
  · nlinarith [mul_pos hk (sub_pos.2 h), hτ.1]

lemma hasDerivAt_legTime {k τ : ℝ} (hk : 0 < k) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (legTime k) (legRate k τ) τ := by
  refine ((hasDerivAt_id τ).div (((hasDerivAt_id τ).const_mul (1 - k)).const_add k)
    (legDenom_pos hk hτ).ne').congr_deriv ?_
  simp only [legRate, id_eq]
  ring

lemma legTime_mem {k τ : ℝ} (hk : 0 < k) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    legTime k τ ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hτ.1 (legDenom_pos hk hτ).le,
    (div_le_one (legDenom_pos hk hτ)).2 (by nlinarith [hτ.1, hτ.2])⟩

lemma legRate_pos {k τ : ℝ} (hk : 0 < k) (hτ : τ ∈ Icc (0 : ℝ) 1) : 0 < legRate k τ :=
  div_pos hk (pow_pos (legDenom_pos hk hτ) 2)

lemma legTime_one {k : ℝ} : legTime k 1 = 1 := by simp [legTime]

lemma legTime_zero {k : ℝ} : legTime k 0 = 0 := by simp [legTime]

lemma legRate_one {k : ℝ} : legRate k 1 = k := by simp [legRate]

lemma legTime_injOn {k : ℝ} (hk : 0 < k) : InjOn (legTime k) (Icc 0 1) := by
  intro s hs t ht h
  rw [legTime, legTime, div_eq_div_iff (legDenom_pos hk hs).ne' (legDenom_pos hk ht).ne'] at h
  exact mul_right_cancel₀ hk.ne' (by linarith)

/-- Points on the way from the centre of a square to a place on a horizontal side. -/
lemma legPath_mem {x y σ : ℝ} (hx : |x| < 1 / 2) (hy : |y| = 1 / 2) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (x * (σ * (2 - σ)), σ * y) ∈ legCone := by
  have h1 : 0 ≤ σ * (2 - σ) := mul_nonneg hσ.1 (by linarith [hσ.2])
  have h2 : σ * (2 - σ) ≤ 1 := by nlinarith [sq_nonneg (1 - σ)]
  have hx' : |x * (σ * (2 - σ))| ≤ 1 / 2 * (σ * (2 - σ)) := by
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_mul_of_nonneg_right hx.le h1
  have hy' : |σ * y| = σ / 2 := by
    rw [abs_mul, hy, abs_of_nonneg hσ.1]; ring
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> dsimp only
  · linarith [(abs_le.1 hx').1]
  · linarith [(abs_le.1 hy'.le).1, hσ.2]
  · linarith [(abs_le.1 hx').2]
  · linarith [(abs_le.1 hy'.le).2, hσ.2]
  · rw [hy']; nlinarith [hσ.1]

/-- What determines a leg: the square with shells, its centre, the place on the side and the
speed and framing with which it arrives there. -/
structure LegData (A : Type*) [TopologicalSpace A] where
  /-- The square. -/
  shell : ShellData A
  /-- The size of the shells. -/
  eps : ℝ
  /-- Their slowness. -/
  delta : ℝ
  /-- The centre. -/
  centre : A → Point
  /-- The place, from the middle of the side. -/
  place : ℝ
  /-- The leg goes up. -/
  upper : Bool
  /-- The speed at the side. -/
  speed : A → ℝ
  /-- The framing at the side, along it. -/
  framing : A → ℝ
  /-- The framing at the centre: `1` or `-1`. -/
  sign : ℝ
  delta_pos : 0 < delta
  eps_pos : 0 < eps
  eps_lt : 2 * eps ^ 2 < 1 / 4
  place_lt : |place| < 1 / 2
  continuous_centre : Continuous centre
  continuous_speed : Continuous speed
  speed_pos : ∀ a, 0 < speed a
  continuous_framing : Continuous framing
  sign_ne_zero : sign ≠ 0
  framing_sign : ∀ a, 0 < framing a * sign
  isFlat_start : ∀ a, 0 < (shell.frame a 0).1 0

namespace LegData

variable {A : Type*} [TopologicalSpace A] (D : LegData A)

/-- Half of the height of the square, with the sign of the side. -/
def side : ℝ := if D.upper then 1 / 2 else -1 / 2

/-- The point of the square at a height parameter. -/
def path (σ : ℝ) : ℝ × ℝ := (D.place * (σ * (2 - σ)), σ * D.side)

/-- The velocity of `path`. -/
def pathRate (σ : ℝ) : ℝ × ℝ := (D.place * (2 - 2 * σ), D.side)

lemma side_sq : D.side ^ 2 = 1 / 4 := by unfold side; split_ifs <;> norm_num

lemma abs_side : |D.side| = 1 / 2 := by unfold side; split_ifs <;> norm_num

lemma side_ne_zero : D.side ≠ 0 := fun h => by simpa [h] using D.side_sq

lemma hasDerivAt_path (σ : ℝ) : HasDerivAt D.path (D.pathRate σ) σ := by
  have h : HasDerivAt (fun u : ℝ => D.place * (u * (2 - u))) (D.place * (2 - 2 * σ)) σ :=
    (((hasDerivAt_id σ).mul ((hasDerivAt_id σ).const_sub 2)).const_mul D.place).congr_deriv
      (by simp only [id_eq]; ring)
  have h' : HasDerivAt (fun u : ℝ => u * D.side) D.side σ := by
    simpa using (hasDerivAt_id σ).mul_const D.side
  exact h.prodMk h'

lemma path_mem {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : D.path σ ∈ legCone :=
  legPath_mem D.place_lt D.abs_side hσ

lemma path_strict {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    |(D.path σ).1| < 2 * |(D.path σ).2| ∨ D.path σ = 0 := by
  rcases hσ.1.eq_or_lt with rfl | h
  · right; simp [path]
  left
  simp only [path]
  rw [abs_mul D.place, abs_mul σ D.side, D.abs_side, abs_of_pos h,
    abs_of_nonneg (mul_nonneg h.le (by linarith [hσ.2]))]
  calc |D.place| * (σ * (2 - σ)) ≤ |D.place| * (2 * σ) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    _ < 1 / 2 * (2 * σ) := mul_lt_mul_of_pos_right D.place_lt (by linarith)
    _ = 2 * (σ * (1 / 2)) := by ring

/-- The framing along the side, interpolated. -/
def width (a : A) (τ : ℝ) : ℝ :=
  (1 - τ) * (D.sign / (D.shell.frame a 0).1 0) + τ * D.framing a

lemma width_ne_zero (a : A) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : D.width a τ ≠ 0 := fun h => by
  have h0 : 0 < D.sign * D.sign / (D.shell.frame a 0).1 0 :=
    div_pos (mul_self_pos.2 D.sign_ne_zero) (D.isFlat_start a)
  have h1 : (1 - τ) * (D.sign * D.sign / (D.shell.frame a 0).1 0) +
      τ * (D.framing a * D.sign) = 0 := by
    calc _ = D.width a τ * D.sign := by rw [width]; ring
      _ = 0 := by rw [h, zero_mul]
  rcases hτ.1.eq_or_lt with rfl | hpos
  · linarith
  · nlinarith [mul_pos hpos (D.framing_sign a), mul_nonneg (sub_nonneg.2 hτ.2) h0.le]

/-- The points and framings of the legs. -/
def curve (a : A) (τ : ℝ) : Point × Point :=
  (D.centre a + D.shell.map D.delta D.eps a (D.path (legTime (D.speed a) τ)),
    D.shell.mapDeriv D.delta D.eps a (D.path (legTime (D.speed a) τ)) (D.width a τ, 0))

/-- The velocities of the legs. -/
def velocity (a : A) (τ : ℝ) : Point :=
  D.shell.mapDeriv D.delta D.eps a (D.path (legTime (D.speed a) τ))
    (legRate (D.speed a) τ • D.pathRate (legTime (D.speed a) τ))

lemma continuousOn_time :
    ContinuousOn (fun p : A × ℝ => legTime (D.speed p.1) p.2) (univ ×ˢ Icc 0 1) := by
  have := D.continuous_speed
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    fun p hp => (legDenom_pos (D.speed_pos _) hp.2).ne'

lemma continuous_width : Continuous fun p : A × ℝ => D.width p.1 p.2 := by
  have := D.shell.continuous_frame
  have := D.continuous_framing
  have hf : Continuous fun p : A × ℝ => (D.shell.frame p.1 0).1 0 := by fun_prop
  exact ((continuous_const.sub continuous_snd).mul
    (continuous_const.div hf fun p => (D.isFlat_start p.1).ne')).add
      (continuous_snd.mul (D.continuous_framing.comp continuous_fst))

lemma continuousOn_point :
    ContinuousOn (fun p : A × ℝ => (p.1, D.path (legTime (D.speed p.1) p.2)))
      (univ ×ˢ Icc 0 1) := by
  have hp : Continuous D.path := by unfold path; fun_prop
  exact continuous_fst.continuousOn.prodMk (hp.comp_continuousOn D.continuousOn_time)

lemma continuousOn_curve :
    ContinuousOn (fun p : A × ℝ => D.curve p.1 p.2) (univ ×ˢ Icc 0 1) := by
  have hm := D.shell.continuous_map D.delta_pos D.eps_pos
  have hd := D.shell.continuous_mapDeriv D.delta_pos D.eps_pos
  have h1 : ContinuousOn (fun p : A × ℝ =>
      ((p.1, D.path (legTime (D.speed p.1) p.2)), ((D.width p.1 p.2, (0 : ℝ)) : ℝ × ℝ)))
      (univ ×ˢ Icc 0 1) :=
    D.continuousOn_point.prodMk (D.continuous_width.continuousOn.prodMk continuousOn_const)
  have h2 := hm.comp_continuousOn D.continuousOn_point
  have h3 := hd.comp_continuousOn h1
  simp only [Function.comp_def] at h2 h3
  simp only [curve]
  exact ((D.continuous_centre.comp continuous_fst).continuousOn.add h2).prodMk h3

lemma continuousOn_velocity :
    ContinuousOn (fun p : A × ℝ => D.velocity p.1 p.2) (univ ×ˢ Icc 0 1) := by
  have := D.continuous_speed
  have hr : ContinuousOn (fun p : A × ℝ => legRate (D.speed p.1) p.2) (univ ×ˢ Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop)
      fun p hp => pow_ne_zero 2 (legDenom_pos (D.speed_pos _) hp.2).ne'
  have hq : Continuous D.pathRate := by unfold pathRate; fun_prop
  have h1 := hq.comp_continuousOn D.continuousOn_time
  simp only [Function.comp_def] at h1
  have h2 := (D.shell.continuous_mapDeriv D.delta_pos D.eps_pos).comp_continuousOn
    (D.continuousOn_point.prodMk (hr.smul h1))
  simp only [Function.comp_def] at h2
  simp only [velocity]
  exact h2

/-- The legs, as arcs from the centre to the side. -/
def arc : TimedArc A where
  curve := D.curve
  velocity := D.velocity
  continuous_curve := D.continuousOn_curve
  continuous_velocity := D.continuousOn_velocity
  hasDerivWithinAt a τ hτ := by
    have h := D.shell.hasDerivAt_map D.delta_pos D.eps_pos (a := a)
      ((D.hasDerivAt_path _).scomp τ (hasDerivAt_legTime (D.speed_pos a) hτ))
    exact (h.const_add (D.centre a)).hasDerivWithinAt

/-- The place on the side. -/
def endPoint : ℝ × ℝ := (D.place, D.side)

lemma path_one : D.path 1 = D.endPoint :=
  Prod.ext (by simp [path, endPoint]; norm_num) (by simp [path, endPoint])

lemma eps_lt_endPoint : 2 * D.eps ^ 2 < D.endPoint.2 ^ 2 := by
  simpa [endPoint, D.side_sq] using D.eps_lt

lemma arc_curve_zero (a : A) : D.arc.curve a 0 = (D.centre a,
    frameMap (D.shell.frame a 0) (D.sign / (D.shell.frame a 0).1 0, 0)) := by
  have h : D.path 0 = 0 := by simp [path]
  simp [arc, curve, legTime_zero, h, D.shell.map_zero, width,
    D.shell.mapDeriv_zero D.delta_pos D.eps_pos]

lemma arc_curve_one (a : A) : D.arc.curve a 1 = (D.centre a + D.shell.square a D.endPoint,
    D.shell.squareDeriv a D.endPoint (D.framing a, 0)) := by
  simp [arc, curve, legTime_one, D.path_one, width,
    D.shell.map_eq_square D.delta_pos D.eps_pos D.eps_lt_endPoint.le,
    D.shell.mapDeriv_eq_square D.delta_pos D.eps_pos D.eps_lt_endPoint]

lemma arc_velocity_zero (a : A) : D.arc.velocity a 0 =
    frameMap (D.shell.frame a 0) ((D.speed a)⁻¹ • (2 * D.place, D.side)) := by
  have h : D.path 0 = 0 := by simp [path]
  have hk := (D.speed_pos a).ne'
  have hr : legRate (D.speed a) 0 = (D.speed a)⁻¹ := by
    simp only [legRate, mul_zero, add_zero]
    field_simp
  simp [arc, velocity, legTime_zero, h, hr, pathRate, mul_comm,
    D.shell.mapDeriv_zero D.delta_pos D.eps_pos]

lemma arc_velocity_one (a : A) : D.arc.velocity a 1 =
    D.shell.squareDeriv a D.endPoint (0, D.speed a * D.side) := by
  simp [arc, velocity, legTime_one, legRate_one, D.path_one, pathRate,
    D.shell.mapDeriv_eq_square D.delta_pos D.eps_pos D.eps_lt_endPoint]

lemma mapDeriv_linear (a : A) (q v w : ℝ × ℝ) (r s : ℝ) :
    D.shell.mapDeriv D.delta D.eps a q (r • v + s • w) =
      r • D.shell.mapDeriv D.delta D.eps a q v + s • D.shell.mapDeriv D.delta D.eps a q w := by
  simp only [ShellData.mapDeriv, frameMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, map_add, map_smul]
  module

/-- Along a fine leg the framing is nowhere tangent. -/
lemma arc_independent {r : ℝ} (hf : D.shell.IsFine D.delta D.eps r) (a : A) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![D.arc.velocity a τ, (D.arc.curve a τ).2] := by
  refine LinearIndependent.pair_iff.2 fun u w huw => ?_
  have hσ := legTime_mem (D.speed_pos a) hτ
  simp only [arc, velocity, curve] at huw
  rw [← D.mapDeriv_linear] at huw
  by_contra hne
  refine hf.mapDeriv_ne_zero a _ (D.path_mem hσ).1 (D.path_strict hσ) _ ?_ huw
  intro h
  have h2 := congrArg Prod.snd h
  simp [pathRate, D.side_ne_zero, (legRate_pos (D.speed_pos a) hτ).ne'] at h2
  have h1 := congrArg Prod.fst h
  simp [h2, D.width_ne_zero a hτ] at h1
  exact hne ⟨h2, h1⟩

end LegData

end Canon.Skein.RibbonLevel

end
