import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Manifold3.LensSpace
import Canon.Manifold3.LensSpace.Sanity
import Canon.Published2.ScharlemannCycle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for the face of a Scharlemann cycle

* In the lens space `L(p, 1)` a meridian disc of the one solid torus is the face of a Scharlemann
  cycle of length `p`, for a sphere that cuts the other solid torus into a handle and a ball.
* A map to the circle that is `1` on the surface has degree `0` along the handle: `p` times the core
  of the handle is a boundary modulo the surface. So a solid torus cut along two meridian discs has
  no Scharlemann cycle.
* The face meets the surface and the handle exactly in its boundary, and the corners are distinct.
-/

namespace Published2.ScharlemannCycleTests

open Metric Set Published2.ScharlemannCycle Manifold3

/-- The unit circle lies continuously in the closed disc. -/
theorem continuous_rim : Continuous rim := by
  unfold rim
  fun_prop

/-- Two lifts of a path in the circle to the line have the same increment. -/
theorem sub_eq_sub_of_exp_eq (a b : C(unitInterval, ℝ))
    (h : ∀ t, Circle.exp (a t) = Circle.exp (b t)) : a 1 - a 0 = b 1 - b 0 := by
  have := Circle.isCoveringMap_exp.eq_of_comp_eq (A := unitInterval) (g₁ := a)
    (g₂ := fun t => b t + (a 0 - b 0)) (by fun_prop) (by fun_prop)
    (funext fun t => by simp [Circle.exp_add, Circle.exp_sub, h]) 0 (by ring)
  have h1 := congrFun this 1
  linarith

variable {M : Type*} [TopologicalSpace M] {S : Set M} {H : closedBall (0 : ℂ) 1 × unitInterval → M}
  {p : ℕ} {z : Fin p → Circle} {D : closedBall (0 : ℂ) 1 → M}

/-- A map to the circle that is `1` on the surface returns to its value along the handle: its lift
to the line has equal values at the two ends. -/
theorem lift_eq_of_isFace (h : IsFace S H z D) (g : C(M, Circle)) (hg : ∀ x ∈ S, g x = 1)
    (α : C(unitInterval, ℝ))
    (hα : ∀ t, Circle.exp (α t) = g (H (⟨0, by simp⟩, t))) : α 0 = α 1 := by
  have hH := h.isEmbedding_handle.continuous
  have hD := h.isEmbedding_disc.continuous
  -- the lift over the handle
  let Λ := Circle.isCoveringMap_exp.liftHomotopy (A := closedBall (0 : ℂ) 1)
    ⟨fun x => g (H (x.2, x.1)), by fun_prop⟩ (ContinuousMap.const _ 0) fun w => by
      simpa using hg _ ((h.handle_mem_iff w 0).2 (Or.inl rfl))
  have hΛ : ∀ t w, Circle.exp (Λ (t, w)) = g (H (w, t)) := fun t w =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts _ _ _) (t, w)
  have hΛ0 : ∀ w, Λ (0, w) = 0 := fun w => Circle.isCoveringMap_exp.liftHomotopy_zero _ _ _ w
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hΛ1 : ∀ w, Λ (1, w) = Λ (1, ⟨0, by simp⟩) := congr_fun <|
    Circle.isCoveringMap_exp.eq_of_comp_eq (A := closedBall (0 : ℂ) 1) (g₁ := fun w => Λ (1, w))
      (g₂ := fun _ => Λ (1, ⟨0, by simp⟩)) (by fun_prop) continuous_const
      (funext fun w => by
        simp only [Function.comp_apply, hΛ]
        rw [hg _ ((h.handle_mem_iff _ 1).2 (Or.inr rfl)),
          hg _ ((h.handle_mem_iff _ 1).2 (Or.inr rfl))])
      ⟨0, by simp⟩ rfl
  -- the lift over the disc
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun w => g (D w), by fun_prop⟩ ⟨0, by simp⟩ _ (Circle.exp_surjective _).choose_spec
  replace hθ : ∀ w, Circle.exp (θ w) = g (D w) := congr_fun hθ
  have hr := continuous_rim
  let F : C(ℝ, ℝ) := ⟨fun s => θ (rim (Circle.exp (Real.pi * s / p))), by fun_prop⟩
  -- the increment over a corner and over an edge
  have hcorner (k : Fin p) : F (2 * k + 1) - F (2 * k) = Λ (1, ⟨0, by simp⟩) := by
    have := sub_eq_sub_of_exp_eq ⟨fun t => F (2 * k + t), by fun_prop⟩
      ⟨fun t => Λ (t, rim (z k)), by fun_prop⟩ fun t => by
        change Circle.exp (θ _) = Circle.exp (Λ _)
        rw [hθ, hΛ, h.corner]
    simpa [hΛ0, hΛ1] using this
  have hedge (k : Fin p) : F (2 * k + 2) = F (2 * k + 1) := by
    have hcl : Icc (0 : ℝ) 1 ⊆ {t | Circle.exp (F (2 * k + 1 + t)) = 1} := by
      rw [← closure_Ioo zero_ne_one]
      refine closure_minimal (fun t ht => ?_) (isClosed_eq (by fun_prop) continuous_const)
      change Circle.exp (θ _) = 1
      rw [hθ]
      exact hg _ (h.edge k t ht).1
    have := sub_eq_sub_of_exp_eq ⟨fun t => F (2 * k + 1 + t), by fun_prop⟩
      (ContinuousMap.const _ 0) fun t => by simpa using hcl t.2
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, Icc.coe_one, Icc.coe_zero,
      add_zero, sub_zero, sub_eq_zero] at this
    rw [← this]
    ring_nf
  have hsum (k : ℕ) (hk : k ≤ p) : F (2 * k) = F 0 + k * Λ (1, ⟨0, by simp⟩) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hcorner ⟨k, hk⟩
      have h2 := hedge ⟨k, hk⟩
      have h3 := ih (by omega)
      push_cast at h1 h2 ⊢
      rw [show 2 * ((k : ℝ) + 1) = 2 * k + 2 by ring, h2]
      linarith
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  have hF : F (2 * p) = F 0 := by
    change θ _ = θ _
    congr 2
    rw [show Real.pi * (2 * p) / p = 2 * Real.pi by field_simp, Circle.exp_two_pi]
    simp
  have h0 : Λ (1, ⟨0, by simp⟩) = 0 := by
    have := hsum p le_rfl
    rw [hF, left_eq_add, mul_eq_zero] at this
    exact this.resolve_left hp
  have := sub_eq_sub_of_exp_eq α ⟨fun t => Λ (t, ⟨0, by simp⟩), by fun_prop⟩ fun t =>
    (hα t).trans (hΛ t _).symm
  simp only [ContinuousMap.coe_mk, h0, hΛ0] at this
  linarith

/-- A solid torus with two meridian discs as the surface, which cut it into two handles, has no
Scharlemann cycle. -/
theorem not_isFace_solidTorus (p : ℕ) (z : Fin p → Circle)
    (D : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 × Circle) :
    ¬ IsFace {x : closedBall (0 : ℂ) 1 × Circle | x.2 ^ 2 = 1}
      (fun x => (x.1, Circle.exp (Real.pi * x.2))) z D := by
  intro h
  have := lift_eq_of_isFace h ⟨fun x => x.2 ^ 2, by fun_prop⟩ (fun x hx => by simpa using hx)
    ⟨fun t => 2 * (Real.pi * t), by fun_prop⟩ fun t => by
      simp [two_mul, Circle.exp_add, sq]
  simp [Real.pi_ne_zero] at this

/-- Different corners of the cycle run along different arcs. -/
theorem injective_of_isFace (h : IsFace S H z D) : Function.Injective z := by
  intro k l hkl
  have h1 := h.corner k 0
  rw [hkl, ← h.corner l 0] at h1
  have h2 := congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ)) (h.isEmbedding_disc.injective h1)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext h2)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  have h3 : ((k : ℤ) : ℝ) = (l + m * p : ℤ) := by
    have := Real.pi_ne_zero
    simp only [Icc.coe_zero] at hm
    field_simp at hm
    push_cast
    linarith
  have h4 : (k : ℤ) = l + m * p := by exact_mod_cast h3
  have h5 := k.2
  have h6 := l.2
  have h7 : (k : ℤ) % p = (l : ℤ) % p := by rw [h4, Int.add_mul_emod_self_right]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h7
  exact Fin.ext (by exact_mod_cast h7)

/-- The face meets the surface and the handle exactly in its boundary. -/
theorem mem_iff_of_isFace (h : IsFace S H z D) (w : closedBall (0 : ℂ) 1) :
    D w ∈ S ∪ range H ↔ ‖(w : ℂ)‖ = 1 := by
  refine ⟨fun hw => (mem_closedBall_zero_iff.1 w.2).antisymm (not_lt.1 fun hlt =>
    h.notMem_of_norm_lt w hlt hw), fun hw => ?_⟩
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.pos
  -- the boundary point as a number in the interval `[0, 2 * p)`
  obtain ⟨s, hs, hsw⟩ : ∃ s ∈ Ico (0 : ℝ) (2 * p), rim (Circle.exp (Real.pi * s / p)) = w := by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    refine ⟨toIcoMod (mul_pos two_pos hp) 0 (p * θ / Real.pi), ?_, Subtype.ext ?_⟩
    · simpa using toIcoMod_mem_Ico (mul_pos two_pos hp) 0 (p * θ / Real.pi)
    · have : Circle.exp (Real.pi * toIcoMod (mul_pos two_pos hp) 0 (p * θ / Real.pi) / p) =
          Circle.exp θ := by
        refine Circle.exp_eq_exp.2 ⟨-toIcoDiv (mul_pos two_pos hp) 0 (p * θ / Real.pi), ?_⟩
        have := Real.pi_ne_zero
        rw [toIcoMod, zsmul_eq_mul]
        push_cast
        field_simp
        ring
      rw [this, hθ]
      rfl
  have h0 : (⌊s / 2⌋₊ : ℝ) ≤ s / 2 := Nat.floor_le (by linarith [hs.1])
  have h1 : s / 2 < ⌊s / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  have hk : ⌊s / 2⌋₊ < p := (Nat.floor_lt (by linarith [hs.1])).2 (by linarith [hs.2])
  rw [← hsw]
  by_cases hle : s - 2 * ⌊s / 2⌋₊ ≤ 1
  · have := h.corner ⟨_, hk⟩ ⟨s - 2 * ⌊s / 2⌋₊, by linarith, hle⟩
    rw [add_sub_cancel] at this
    exact Or.inr ⟨_, this.symm⟩
  · have := h.edge ⟨_, hk⟩ (s - 2 * ⌊s / 2⌋₊ - 1) ⟨by linarith, by linarith⟩
    rw [add_assoc, add_sub_cancel, add_sub_cancel] at this
    exact Or.inl this.1

theorem norm_rim (c : Circle) : ‖(rim c : ℂ)‖ = 1 :=
  c.norm_coe

/-- A handle in the lens space `L(p, 1)`: half of the solid torus of the points whose first
coordinate has norm at most `3 / 5`. -/
noncomputable def lensHandle (p : ℕ) (x : closedBall (0 : ℂ) 1 × unitInterval) : LensSpace p 1 :=
  LensSpace.mk p 1 <| ComplexSphere.mk (3 / 5 * x.1)
    (√(1 - (3 / 5 * ‖(x.1 : ℂ)‖) ^ 2) * Circle.exp (Real.pi * x.2 / p)) <| by
      have h1 : ‖(x.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.1.2
      have h2 := norm_nonneg (x.1 : ℂ)
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt (by nlinarith)]
      norm_num

/-- A meridian disc of the other solid torus. -/
noncomputable def lensDisc (p : ℕ) (w : closedBall (0 : ℂ) 1) : LensSpace p 1 :=
  LensSpace.mk p 1 <| ComplexSphere.mk √(1 - (4 / 5 * ‖(w : ℂ)‖) ^ 2) (4 / 5 * w) <| by
    have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have h2 := norm_nonneg (w : ℂ)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by nlinarith)]
    norm_num

/-- The boundary of the other half of the solid torus, which is a ball. -/
def lensSphere (p : ℕ) : Set (LensSpace p 1) :=
  LensSpace.mk p 1 '' {x | (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ 3 / 5 ∧
      ((x : EuclideanSpace ℂ (Fin 2)) 1 ^ p).im = 0) ∨
    (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = 3 / 5 ∧ ((x : EuclideanSpace ℂ (Fin 2)) 1 ^ p).im ≤ 0)}

/-- The norm of the first coordinate and the `p`-th power of the second are well defined on the
lens space. -/
theorem eq_of_mk_eq {p : ℕ} (hp : 0 < p) {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : LensSpace.mk p 1 x = LensSpace.mk p 1 y) :
    ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ ∧
      (x : EuclideanSpace ℂ (Fin 2)) 1 ^ p = (y : EuclideanSpace ℂ (Fin 2)) 1 ^ p := by
  obtain ⟨ξ, hξ, h0⟩ := (LensSpace.Sanity.mk_one_right_eq_iff p hp x y).1 h
  rw [h0, PiLp.smul_apply, PiLp.smul_apply, norm_smul, smul_eq_mul, mul_pow, hξ,
    Complex.norm_eq_one_of_pow_eq_one hξ hp.ne', one_mul, one_mul]
  exact ⟨rfl, rfl⟩

theorem mk_mem_lensSphere {p : ℕ} (hp : 0 < p) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk p 1 x ∈ lensSphere p ↔ (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ 3 / 5 ∧
      ((x : EuclideanSpace ℂ (Fin 2)) 1 ^ p).im = 0) ∨
    (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = 3 / 5 ∧
      ((x : EuclideanSpace ℂ (Fin 2)) 1 ^ p).im ≤ 0) := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, hxy⟩
  obtain ⟨h0, h1⟩ := eq_of_mk_eq hp hxy
  rwa [mem_ofPred_eq, h0, h1] at hy

theorem pow_handle {p : ℕ} (hp : 0 < p) (r t : ℝ) :
    ((r : ℂ) * Circle.exp (Real.pi * t / p)) ^ p = (r ^ p : ℝ) * Circle.exp (Real.pi * t) := by
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rw [mul_pow, ← Circle.coe_pow, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ this]
  push_cast
  rfl


theorem sqrt_handle_pos (w : closedBall (0 : ℂ) 1) {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) :
    0 < √(1 - (c * ‖(w : ℂ)‖) ^ 2) := by
  have h2 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have h3 := norm_nonneg (w : ℂ)
  have h4 : c * ‖(w : ℂ)‖ ≤ c := mul_le_of_le_one_right h0 h2
  have h5 : 0 ≤ c * ‖(w : ℂ)‖ := by positivity
  exact Real.sqrt_pos.2 (by nlinarith)

theorem im_pow_handle {p : ℕ} (hp : 0 < p) (r t : ℝ) :
    (((r : ℂ) * Circle.exp (Real.pi * t / p)) ^ p).im = r ^ p * Real.sin (Real.pi * t) := by
  rw [pow_handle hp, Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem handle_mem_iff {p : ℕ} (hp : 0 < p) (w : closedBall (0 : ℂ) 1) (t : unitInterval) :
    lensHandle p (w, t) ∈ lensSphere p ↔ t = 0 ∨ t = 1 := by
  have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have hr := pow_pos (sqrt_handle_pos w (c := 3 / 5) (by norm_num) (by norm_num)) p
  have hn : ‖(3 / 5 * w : ℂ)‖ ≤ 3 / 5 := by
    rw [norm_mul]
    norm_num
    linarith
  have ht : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by have := t.2.1; positivity)
      (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
  have hsin : Real.sin (Real.pi * t) = 0 ↔ t = 0 ∨ t = 1 := by
    constructor
    · intro h
      by_contra! hne
      refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ?_) ?_).ne' h
      · exact unitInterval.pos_iff_ne_zero.2 hne.1
      · exact mul_lt_of_lt_one_right Real.pi_pos (unitInterval.lt_one_iff_ne_one.2 hne.2)
    · rintro (rfl | rfl) <;> simp
  rw [lensHandle, mk_mem_lensSphere hp, ComplexSphere.mk_zero, ComplexSphere.mk_one,
    im_pow_handle hp, ← hsin]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact (mul_eq_zero.1 h).resolve_left hr.ne'
    · exact le_antisymm (nonpos_of_mul_nonpos_right h hr) ht
  · intro h
    exact Or.inl ⟨hn, by rw [h, mul_zero]⟩

theorem injective_lensHandle {p : ℕ} (hp : 0 < p) : Function.Injective (lensHandle p) := by
  rintro ⟨w, t⟩ ⟨w', t'⟩ h
  have hr := sqrt_handle_pos w (c := 3 / 5) (by norm_num) (by norm_num)
  obtain ⟨h0, h1⟩ := eq_of_mk_eq hp h
  simp only [ComplexSphere.mk_zero, ComplexSphere.mk_one, norm_mul] at h0 h1
  replace h0 := mul_left_cancel₀ (by norm_num) h0
  rw [pow_handle hp, pow_handle hp, ← h0] at h1
  replace h1 := congrArg Complex.re
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (pow_pos hr p).ne') h1)
  rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
    at h1
  have hI (s : unitInterval) : Real.pi * s ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le s.2.1, mul_le_of_le_one_right Real.pi_pos.le s.2.2⟩
  obtain rfl : t = t' :=
    Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (hI t) (hI t') h1))
  obtain ⟨ξ, -, hξ⟩ := (LensSpace.Sanity.mk_one_right_eq_iff p hp _ _).1 h
  have e0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) hξ
  have e1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) hξ
  simp only [ComplexSphere.mk_zero, ComplexSphere.mk_one, PiLp.smul_apply, smul_eq_mul, ← h0]
    at e0 e1
  obtain rfl : ξ = 1 := (right_eq_mul₀
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _))).1 e1
  rw [one_mul] at e0
  rw [Subtype.ext (mul_left_cancel₀ (by norm_num) e0.symm)]

theorem injective_lensDisc {p : ℕ} (hp : 0 < p) : Function.Injective (lensDisc p) := by
  intro w w' h
  have hr := sqrt_handle_pos w (c := 4 / 5) (by norm_num) (by norm_num)
  obtain ⟨h0, -⟩ := eq_of_mk_eq hp h
  obtain ⟨ξ, -, hξ⟩ := (LensSpace.Sanity.mk_one_right_eq_iff p hp _ _).1 h
  have e0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) hξ
  have e1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) hξ
  simp only [ComplexSphere.mk_zero, ComplexSphere.mk_one, PiLp.smul_apply, smul_eq_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h0 e0 e1
  rw [← h0] at e0
  obtain rfl : ξ = 1 := (right_eq_mul₀ (Complex.ofReal_ne_zero.2 hr.ne')).1 e0
  rw [one_mul] at e1
  exact Subtype.ext (mul_left_cancel₀ (by norm_num) e1.symm)

/-- In the lens space `L(p, 1)` the meridian disc of a solid torus is the face of a Scharlemann
cycle of length `p`. -/
theorem isFace_lensDisc (p : ℕ) (hp : 0 < p) :
    IsFace (lensSphere p) (lensHandle p) (fun k : Fin p => Circle.exp (-(2 * Real.pi * k / p)))
      (lensDisc p) := by
  have := LensSpace.Sanity.t2Space p hp 1
  have hmk : Continuous (LensSpace.mk p 1) := (LensSpace.Sanity.isQuotientMap_mk p 1).continuous
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  refine ⟨hp, ?_, handle_mem_iff hp, ?_, fun w hw => ?_, fun k t => ?_, fun k t ht => ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ (injective_lensHandle hp)).isEmbedding
    refine hmk.comp (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · change Continuous fun x : closedBall (0 : ℂ) 1 × unitInterval => 3 / 5 * (x.1 : ℂ)
      fun_prop
    · change Continuous fun x : closedBall (0 : ℂ) 1 × unitInterval =>
        (√(1 - (3 / 5 * ‖(x.1 : ℂ)‖) ^ 2) * Circle.exp (Real.pi * x.2 / p) : ℂ)
      fun_prop
  · refine (Continuous.isClosedEmbedding ?_ (injective_lensDisc hp)).isEmbedding
    refine hmk.comp (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · change Continuous fun w : closedBall (0 : ℂ) 1 => (√(1 - (4 / 5 * ‖(w : ℂ)‖) ^ 2) : ℂ)
      fun_prop
    · change Continuous fun w : closedBall (0 : ℂ) 1 => 4 / 5 * (w : ℂ)
      fun_prop
  · have h0 := norm_nonneg (w : ℂ)
    have h1 : 3 / 5 < √(1 - (4 / 5 * ‖(w : ℂ)‖) ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have h2 : 3 / 5 < ‖(√(1 - (4 / 5 * ‖(w : ℂ)‖) ^ 2) : ℂ)‖ := by
      rwa [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rintro (h | ⟨⟨v, t⟩, h⟩)
    · rw [lensDisc, mk_mem_lensSphere hp, ComplexSphere.mk_zero] at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      exacts [h2.not_ge h, h2.ne' h]
    · have := (eq_of_mk_eq hp h).1
      simp only [ComplexSphere.mk_zero] at this
      rw [← this, norm_mul] at h2
      have hv : ‖(v : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
      norm_num at h2
      linarith
  · refine (LensSpace.Sanity.mk_one_right_eq_iff p hp _ _).2
      ⟨Circle.exp (-(2 * Real.pi * k / p)), ?_, ?_⟩
    · rw [← Circle.coe_pow, ← Circle.exp_natCast_mul, Circle.exp_eq_one.2 ⟨-k, ?_⟩,
        Circle.coe_one]
      push_cast
      field_simp
    · ext i
      fin_cases i
      · change (3 / 5 * (Circle.exp (-(2 * Real.pi * k / p)) : ℂ)) =
          Circle.exp (-(2 * Real.pi * k / p)) * (√(1 - (4 / 5 * ‖(rim _ : ℂ)‖) ^ 2) : ℂ)
        rw [norm_rim, show 1 - (4 / 5 * 1 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        push_cast
        ring
      · change (√(1 - (3 / 5 * ‖(rim _ : ℂ)‖) ^ 2) : ℂ) * Circle.exp (Real.pi * t / p) =
          Circle.exp (-(2 * Real.pi * k / p)) *
            (4 / 5 * (Circle.exp (Real.pi * (2 * k + t) / p) : ℂ))
        rw [norm_rim, show 1 - (3 / 5 * 1 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num), mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add,
          show -(2 * Real.pi * k / p) + Real.pi * (2 * k + t) / p = Real.pi * t / p by ring]
        push_cast
        rfl
  · have hsin : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
        (mul_lt_of_lt_one_right Real.pi_pos ht.2)
    have him : ((4 / 5 * (Circle.exp (Real.pi * (2 * k + 1 + t) / p) : ℂ)) ^ p).im < 0 := by
      have h45 : (4 / 5 : ℂ) = (4 / 5 : ℝ) := by norm_num
      rw [h45, im_pow_handle hp,
        show Real.pi * (2 * k + 1 + t) = Real.pi * t + Real.pi + k * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
      have : 0 < (4 / 5 : ℝ) ^ p := by positivity
      nlinarith
    constructor
    · refine (mk_mem_lensSphere hp _).2 (Or.inr ⟨?_, him.le⟩)
      rw [ComplexSphere.mk_zero, norm_rim, show 1 - (4 / 5 * 1 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    · rintro ⟨⟨v, s⟩, h⟩
      have h1 := congrArg Complex.im (eq_of_mk_eq hp h).2
      simp only [ComplexSphere.mk_one] at h1
      rw [im_pow_handle hp] at h1
      have h2 : 0 ≤ Real.sin (Real.pi * s) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.2.1)
          (mul_le_of_le_one_right Real.pi_pos.le s.2.2)
      have h3 := mul_nonneg (pow_nonneg (Real.sqrt_nonneg (1 - (3 / 5 * ‖(v : ℂ)‖) ^ 2)) p) h2
      exact absurd (h1 ▸ h3) him.not_ge

/-- There are Scharlemann cycles of every length. -/
theorem exists_isFace (p : ℕ) (hp : 0 < p) :
    ∃ (S : Set (LensSpace p 1)) (H : closedBall (0 : ℂ) 1 × unitInterval → LensSpace p 1)
      (z : Fin p → Circle) (D : closedBall (0 : ℂ) 1 → LensSpace p 1), IsFace S H z D :=
  ⟨_, _, _, _, isFace_lensDisc p hp⟩

end Published2.ScharlemannCycleTests
