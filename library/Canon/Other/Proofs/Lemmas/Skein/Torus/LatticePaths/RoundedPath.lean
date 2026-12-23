import Canon.Other.Proofs.Lemmas.Analysis.RoundedPolygon
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Mosaic
import Canon.Other.Proofs.Lemmas.Skein.Torus.LatticePaths.Staircase

/-!
# Rounded staircases and their time changes

A staircase of corners, rounded, is run through in a time that reaches the corners near the
equidistant times `k / period`. Near such a time the curve stays in the box of the neighbouring
corners and moves in the directions of their legs.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.Skein.Torus.Lattice

namespace Corners

variable {N n : ℕ} (C : Corners N n) (i : Fin n)

/-- The vertices of a staircase in the plane of angles. -/
def vertex (k : ℤ) : ℝ × ℝ := Mosaic.scale N • Mosaic.latticePoint (C.path i k)

/-- The rounded staircase in the plane of angles. -/
def curve (τ : ℝ) : ℝ × ℝ := rounded (C.vertex i) τ

/-- The time on the staircase at the time `t` of a component of period one. -/
def time (t : ℝ) : ℝ := rounded (fun k => (C.offset i k : ℝ)) (C.period * t)

/-- The time change is smooth. -/
lemma contDiff_time : ContDiff ℝ ∞ (C.time i) :=
  (contDiff_rounded_curve _).comp (contDiff_const.mul contDiff_id)

/-- The rounded staircase is smooth. -/
lemma contDiff_curve : ContDiff ℝ ∞ (C.curve i) := contDiff_rounded_curve _

/-- After one period the time has grown by the steps of the component. -/
lemma time_add_one (t : ℝ) : C.time i (t + 1) = C.time i t + C.steps i := by
  rw [time, mul_add, mul_one, time,
    show (C.period : ℝ) * t + (C.period : ℝ) = C.period * t + ((C.period : ℤ) : ℝ) by
      push_cast; ring]
  exact rounded_add_period _ (fun k => by rw [C.offset_period]; push_cast; rfl) _

/-- After the steps of the component the staircase has made the turns of the component. -/
lemma curve_add_steps (hN : N ≠ 0) (τ : ℝ) :
    C.curve i (τ + C.steps i) =
      C.curve i τ + (((C.shift i).1 : ℝ) * (2 * π), ((C.shift i).2 : ℝ) * (2 * π)) := by
  refine rounded_add_period _ (fun k => ?_) _
  simp only [vertex, C.path_add_steps, Mosaic.latticePoint, Mosaic.scale, Prod.fst_add,
    Prod.snd_add, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  ext <;> simp only <;> field_simp

/-- The time moves forward. -/
lemma exists_hasDerivAt_time (t : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (C.time i) d t := by
  set u := (C.period : ℝ) * t
  have h := hasDerivAt_rounded (fun k => (C.offset i k : ℝ)) (i := round u) (t := u)
    ((abs_sub_round u).trans_lt (by norm_num))
  have hu : HasDerivAt (fun s : ℝ => (C.period : ℝ) * s) (C.period : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (C.period : ℝ)
  refine ⟨_, ?_, h.comp t hu⟩
  have pos : ∀ k, (0 : ℝ) < (C.offset i (k + 1) : ℝ) - C.offset i k := fun k =>
    sub_pos.2 (by exact_mod_cast C.strictMono_offset i (lt_add_one k))
  have h1 := pos (round u - 1)
  rw [sub_add_cancel] at h1
  obtain ⟨w0, w1⟩ := cornerWeight_mem_Icc (u - round u)
  refine mul_pos ?_ (by have := C.two_le; positivity)
  simp only [smul_eq_mul]
  rcases w0.eq_or_lt with h' | h'
  · rw [← h']; simpa using h1
  · nlinarith [pos (round u), mul_pos h' (pos (round u)),
      mul_nonneg (sub_nonneg.2 w1) h1.le]

/-- Near the time `k / period` the time lies between the neighbouring corners. -/
lemma time_mem_Icc {t : ℝ} {k : ℤ} (h1 : (k : ℝ) ≤ C.period * t)
    (h2 : (C.period : ℝ) * t < k + 1) :
    C.time i t ∈ Icc (C.offset i (k - 1) : ℝ) (C.offset i (k + 2)) := by
  set u := (C.period : ℝ) * t
  obtain ⟨r1, r2⟩ := abs_le.1 (abs_sub_round u)
  have hk1 : k ≤ round u := by
    by_contra hc
    have : (round u : ℝ) ≤ k - 1 := mod_cast (by omega : round u ≤ k - 1)
    linarith
  have hk2 : round u ≤ k + 1 := by
    by_contra hc
    have : (k : ℝ) + 2 ≤ round u := mod_cast (by omega : k + 2 ≤ round u)
    linarith
  refine convexHull_min ?_ (convex_Icc _ _)
    (rounded_mem_convexHull _ (abs_le.2 ⟨r1, r2⟩) : C.time i t ∈ _)
  have hm := (C.strictMono_offset i).monotone
  rintro x (rfl | rfl | rfl) <;> constructor <;>
    exact_mod_cast hm (by omega)

/-- Between two corners the rounded staircase moves with a combination of two of the steps of the
legs next to and between them, and stays in the hull of three of their vertices. -/
lemma exists_near {a b : ℤ} {τ : ℝ} (h : τ ∈ Icc (C.offset i a : ℝ) (C.offset i b)) :
    ∃ e w, C.offset i a ≤ e ∧ e ≤ C.offset i b ∧ w ∈ Icc (0 : ℝ) 1 ∧
      C.curve i τ ∈ convexHull ℝ {C.vertex i (e - 1), C.vertex i e, C.vertex i (e + 1)} ∧
      HasDerivAt (C.curve i) ((1 - w) • (C.vertex i e - C.vertex i (e - 1)) +
        w • (C.vertex i (e + 1) - C.vertex i e)) τ := by
  obtain ⟨r1, r2⟩ := abs_le.1 (abs_sub_round τ)
  refine ⟨round τ, cornerWeight (τ - round τ), ?_, ?_, cornerWeight_mem_Icc _,
    rounded_mem_convexHull _ (abs_le.2 ⟨r1, r2⟩),
    hasDerivAt_rounded _ ((abs_sub_round τ).trans_lt (by norm_num))⟩
  · by_contra hc
    have : (round τ : ℝ) ≤ C.offset i a - 1 := mod_cast (by omega : round τ ≤ C.offset i a - 1)
    linarith [h.1]
  · by_contra hc
    have : (C.offset i b : ℝ) + 1 ≤ round τ := mod_cast (by omega : C.offset i b + 1 ≤ round τ)
    linarith [h.2]

/-- The vertices next to the times between two corners are bounded as the corners next to and
between these are. -/
lemma path_le {a b e : ℤ} {c : ℤ} (h : C.offset i a - 1 ≤ e) (h' : e ≤ C.offset i b + 1) :
    ((∀ l ∈ Finset.Icc (a - 1) (b + 1), C.x i l ≤ c) → (C.path i e).1 ≤ c) ∧
    ((∀ l ∈ Finset.Icc (a - 1) (b + 1), c ≤ C.x i l) → c ≤ (C.path i e).1) ∧
    ((∀ l ∈ Finset.Icc (a - 1) (b + 1), C.y i l ≤ c) → (C.path i e).2 ≤ c) ∧
    ((∀ l ∈ Finset.Icc (a - 1) (b + 1), c ≤ C.y i l) → c ≤ (C.path i e).2) := by
  have e1 := C.offset_succ i (a - 1); have e2 := C.offset_succ i b
  have := C.one_le_xLength i (a - 1); have := C.one_le_yLength i (a - 1)
  have := C.one_le_xLength i b; have := C.one_le_yLength i b
  rw [sub_add_cancel] at e1
  obtain ⟨l, hl, hl', hla, hlb⟩ : ∃ l, C.offset i l ≤ e ∧ e ≤ C.offset i (l + 1) ∧
      a - 1 ≤ l ∧ l ≤ b := by
    obtain ⟨p, q⟩ := C.offset_leg i e
    rcases le_or_gt (C.leg i e) b with hb | hb
    · refine ⟨_, p, q.le, ?_, hb⟩
      by_contra hc
      have := (C.strictMono_offset i).monotone (show C.leg i e + 1 ≤ a - 1 by omega)
      omega
    · have := (C.strictMono_offset i).monotone (show b + 1 ≤ C.leg i e by omega)
      refine ⟨b, by omega, by omega, ?_, le_rfl⟩
      by_contra hc
      have := (C.strictMono_offset i).monotone (show b + 1 ≤ a - 1 by omega)
      omega
  obtain ⟨⟨x1, x2⟩, y1, y2⟩ := C.path_mem_box i hl hl'
  have m1 : l ∈ Finset.Icc (a - 1) (b + 1) := Finset.mem_Icc.2 ⟨hla, by omega⟩
  have m2 : l + 1 ∈ Finset.Icc (a - 1) (b + 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  exact ⟨fun H => x2.trans (max_le (H _ m1) (H _ m2)),
    fun H => (le_min (H _ m1) (H _ m2)).trans x1,
    fun H => y2.trans (max_le (H _ m1) (H _ m2)),
    fun H => (le_min (H _ m1) (H _ m2)).trans y1⟩

/-- The four bounds of a point of the rounded staircase between two corners. -/
lemma curve_le {a b : ℤ} {τ : ℝ} (h : τ ∈ Icc (C.offset i a : ℝ) (C.offset i b)) (c : ℤ) :
    ((∀ l ∈ Finset.Icc (a - 1) (b + 1), C.x i l ≤ c) →
        (C.curve i τ).1 ≤ Mosaic.scale N * c) ∧
    ((∀ l ∈ Finset.Icc (a - 1) (b + 1), c ≤ C.x i l) →
        Mosaic.scale N * c ≤ (C.curve i τ).1) ∧
    ((∀ l ∈ Finset.Icc (a - 1) (b + 1), C.y i l ≤ c) →
        (C.curve i τ).2 ≤ Mosaic.scale N * c) ∧
    ((∀ l ∈ Finset.Icc (a - 1) (b + 1), c ≤ C.y i l) →
        Mosaic.scale N * c ≤ (C.curve i τ).2) := by
  obtain ⟨e, w, he, he', -, hmem, -⟩ := C.exists_near i h
  have hs : 0 ≤ Mosaic.scale N := by unfold Mosaic.scale; positivity
  have hb : ∀ z ∈ ({e - 1, e, e + 1} : Set ℤ), C.offset i a - 1 ≤ z ∧ z ≤ C.offset i b + 1 := by
    rintro z (rfl | rfl | rfl) <;> omega
  have hl : IsLinearMap ℝ (Prod.fst : ℝ × ℝ → ℝ) ∧ IsLinearMap ℝ (Prod.snd : ℝ × ℝ → ℝ) :=
    ⟨(LinearMap.fst ℝ ℝ ℝ).isLinear, (LinearMap.snd ℝ ℝ ℝ).isLinear⟩
  have key : ∀ {p : ℝ × ℝ → Prop}, Convex ℝ {v | p v} →
      (∀ z, C.offset i a - 1 ≤ z → z ≤ C.offset i b + 1 → p (C.vertex i z)) →
      p (C.curve i τ) := fun {p} hc hp => convexHull_min (by
    rintro v (rfl | rfl | rfl) <;> exact hp _ (by omega) (by omega)) hc hmem
  refine ⟨fun H => key (convex_halfSpace_le hl.1 _) fun z z1 z2 => ?_,
    fun H => key (convex_halfSpace_ge hl.1 _) fun z z1 z2 => ?_,
    fun H => key (convex_halfSpace_le hl.2 _) fun z z1 z2 => ?_,
    fun H => key (convex_halfSpace_ge hl.2 _) fun z z1 z2 => ?_⟩ <;>
    refine mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hs
  exacts [(C.path_le i z1 z2).1 H, (C.path_le i z1 z2).2.1 H, (C.path_le i z1 z2).2.2.1 H,
    (C.path_le i z1 z2).2.2.2 H]

/-- Between two corners at which one coordinate moves in one direction along the legs next to and
between them, the velocity of the rounded staircase has no component against it. -/
lemma deriv_curve_nonneg {a b : ℤ} {τ : ℝ} (h : τ ∈ Icc (C.offset i a : ℝ) (C.offset i b))
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ((∀ l ∈ Finset.Icc (a - 1) b, 0 < σ * (C.x i (l + 1) - C.x i l)) →
        0 ≤ (σ : ℝ) * (deriv (C.curve i) τ).1) ∧
    ((∀ l ∈ Finset.Icc (a - 1) b, 0 < σ * (C.y i (l + 1) - C.y i l)) →
        0 ≤ (σ : ℝ) * (deriv (C.curve i) τ).2) := by
  obtain ⟨e, w, he, he', ⟨w0, w1⟩, -, hd⟩ := C.exists_near i h
  rw [hd.deriv]
  have hs : 0 ≤ Mosaic.scale N := by unfold Mosaic.scale; positivity
  have hstep : ∀ z, C.offset i a - 1 ≤ z → z ≤ C.offset i b →
      ((∀ l ∈ Finset.Icc (a - 1) b, 0 < σ * (C.x i (l + 1) - C.x i l)) →
          0 ≤ σ * (C.step i z).1) ∧
      ((∀ l ∈ Finset.Icc (a - 1) b, 0 < σ * (C.y i (l + 1) - C.y i l)) →
          0 ≤ σ * (C.step i z).2) := by
    intro z z1 z2
    obtain ⟨p, q⟩ := C.offset_leg i z
    have e1 := C.offset_succ i (a - 1)
    have := C.one_le_xLength i (a - 1); have := C.one_le_yLength i (a - 1)
    rw [sub_add_cancel] at e1
    have hl : C.leg i z ∈ Finset.Icc (a - 1) b := Finset.mem_Icc.2 ⟨by
      by_contra hc
      have := (C.strictMono_offset i).monotone (show C.leg i z + 1 ≤ a - 1 by omega)
      omega, by
      by_contra hc
      have := C.strictMono_offset i (show b < C.leg i z by omega)
      omega⟩
    rw [step, C.path_step i p q]
    have key : ∀ d : ℤ, 0 < σ * d → 0 ≤ σ * d.sign := fun d hd' => by
      rcases hσ with rfl | rfl
      · simp [Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < d)]
      · simp [Int.sign_eq_neg_one_of_neg (by omega : d < (0 : ℤ))]
    constructor <;> intro H <;> split_ifs <;>
      first | exact key _ (H _ hl) | simp
  have hv : ∀ z, C.vertex i (z + 1) - C.vertex i z =
      (Mosaic.scale N * (C.step i z).1, Mosaic.scale N * (C.step i z).2) := fun z => by
    simp only [vertex, step, Mosaic.latticePoint, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    ext <;> simp <;> ring
  have h0 := hv (e - 1)
  rw [sub_add_cancel] at h0
  rw [h0, hv]
  have key : ∀ u v : ℤ, 0 ≤ σ * u → 0 ≤ σ * v →
      0 ≤ (σ : ℝ) * ((1 - w) * (Mosaic.scale N * u) + w * (Mosaic.scale N * v)) :=
    fun u v hu hv => by
    have hu' : (0 : ℝ) ≤ σ * u := mod_cast hu
    have hv' : (0 : ℝ) ≤ σ * v := mod_cast hv
    rw [show (σ : ℝ) * ((1 - w) * (Mosaic.scale N * u) + w * (Mosaic.scale N * v)) =
      Mosaic.scale N * ((1 - w) * (σ * u) + w * (σ * v)) by ring]
    exact mul_nonneg hs (add_nonneg (mul_nonneg (by linarith) hu') (mul_nonneg w0 hv'))
  exact ⟨fun H => key _ _ ((hstep _ (by omega) (by omega)).1 H) ((hstep _ (by omega) he').1 H),
    fun H => key _ _ ((hstep _ (by omega) (by omega)).2 H) ((hstep _ (by omega) he').2 H)⟩

/-- Two successive steps are never opposite. -/
lemma step_succ_ne_neg (t : ℤ) : C.step i (t + 1) ≠ -C.step i t := by
  obtain ⟨p, q⟩ := C.offset_leg i t
  set k := C.leg i t
  have a1 := C.one_le_xLength i k; have b1 := C.one_le_yLength i k
  have a2 := C.one_le_xLength i (k + 1); have b2 := C.one_le_yLength i (k + 1)
  have e := C.offset_succ i k; have e' := C.offset_succ i (k + 1)
  have hx : (C.x i (k + 1) - C.x i k).sign ≠ 0 := fun h0 =>
    C.x_succ_ne i k (sub_eq_zero.1 (Int.sign_eq_zero_iff_zero.1 h0))
  have hy : (C.y i (k + 1) - C.y i k).sign ≠ 0 := fun h0 =>
    C.y_succ_ne i k (sub_eq_zero.1 (Int.sign_eq_zero_iff_zero.1 h0))
  rcases lt_or_ge (t + 1) (C.offset i (k + 1)) with h | h
  · rw [step, step, C.path_step i (k := k) (by omega) h, C.path_step i p q]
    generalize (C.x i (k + 1) - C.x i k).sign = g at hx ⊢
    generalize (C.y i (k + 1) - C.y i k).sign = f at hy ⊢
    split_ifs <;> simp only [ne_eq, Prod.neg_mk, Prod.mk.injEq] <;> omega
  · rw [step, step, C.path_step i (k := k + 1) (by omega) (by omega), C.path_step i p q,
      if_pos (by omega), if_neg (by omega)]
    generalize (C.x i (k + 1 + 1) - C.x i (k + 1)).sign = g
    generalize (C.y i (k + 1) - C.y i k).sign = f at hy ⊢
    simp only [ne_eq, Prod.neg_mk, Prod.mk.injEq]
    omega

/-- A rounded staircase is immersed. -/
lemma deriv_curve_ne_zero (hN : N ≠ 0) (τ : ℝ) : deriv (C.curve i) τ ≠ 0 := by
  have hd := hasDerivAt_rounded (C.vertex i) (i := round τ) (t := τ)
    ((abs_sub_round τ).trans_lt (by norm_num))
  rw [show deriv (C.curve i) τ = _ from hd.deriv]
  set w := cornerWeight (τ - round τ)
  intro h0
  have hs : Mosaic.scale N ≠ 0 := by
    unfold Mosaic.scale
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    positivity
  have hne := C.step_succ_ne_neg i (round τ - 1)
  rw [sub_add_cancel] at hne
  have hu := C.step_unit i (round τ - 1)
  have hv := C.step_unit i (round τ)
  have e1 := congrArg Prod.fst h0
  have e2 := congrArg Prod.snd h0
  simp only [vertex, Mosaic.latticePoint, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, ← mul_sub,
    mul_left_comm _ (Mosaic.scale N), ← mul_add, mul_eq_zero, hs, false_or, ← Int.cast_sub] at e1 e2
  have s1 : C.step i (round τ - 1) = C.path i (round τ) - C.path i (round τ - 1) := by
    rw [step, sub_add_cancel]
  rw [s1] at hu hne
  rw [step] at hv hne
  obtain ⟨u, hu'⟩ : ∃ u, C.path i (round τ) - C.path i (round τ - 1) = u := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, C.path i (round τ + 1) - C.path i (round τ) = v := ⟨_, rfl⟩
  have a1 : (C.path i (round τ)).1 - (C.path i (round τ - 1)).1 = u.1 := by rw [← hu']; rfl
  have a2 : (C.path i (round τ)).2 - (C.path i (round τ - 1)).2 = u.2 := by rw [← hu']; rfl
  have a3 : (C.path i (round τ + 1)).1 - (C.path i (round τ)).1 = v.1 := by rw [← hv']; rfl
  have a4 : (C.path i (round τ + 1)).2 - (C.path i (round τ)).2 = v.2 := by rw [← hv']; rfl
  rw [a1, a3] at e1
  rw [a2, a4] at e2
  rw [hu'] at hu hne
  rw [hv'] at hv hne
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [Prod.neg_mk, ne_eq, Prod.mk.injEq, not_and] at hne
  rcases hu with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases hv with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    simp at hne e1 e2 <;> linarith

end Corners

end Canon.Skein.Torus.Lattice

end
