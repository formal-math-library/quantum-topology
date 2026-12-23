import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Mosaic
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Staircase

/-!
# Straightening a staircase in the plane

A rounded staircase is a graph over its height, which grows at unit speed. Interpolating linearly
to a straight line of the same height keeps all translates by periods apart, and a suitable offset
of the line keeps the whole interpolation off the centres of the cells in the orbit of `N / 2`.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.Skein.Torus.Lattice

/-- The dot product of a lattice vector with a point of the plane. -/
def realDot (a : ℤ × ℤ) (x : ℝ × ℝ) : ℝ := (a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2

/-- The dot product is additive in the point. -/
lemma realDot_add (a : ℤ × ℤ) (x y : ℝ × ℝ) : realDot a (x + y) = realDot a x + realDot a y := by
  simp [realDot]; ring

/-- The dot product respects differences of points. -/
lemma realDot_sub (a : ℤ × ℤ) (x y : ℝ × ℝ) : realDot a (x - y) = realDot a x - realDot a y := by
  simp [realDot]; ring

/-- The dot product respects multiples of points. -/
lemma realDot_smul (a : ℤ × ℤ) (c : ℝ) (x : ℝ × ℝ) : realDot a (c • x) = c * realDot a x := by
  simp [realDot]; ring

/-- At a lattice point it is the dot product of lattice vectors. -/
lemma realDot_latticePoint (a v : ℤ × ℤ) :
    realDot a (Mosaic.latticePoint v) = (dot a v : ℝ) := by
  simp [realDot, dot, Mosaic.latticePoint]

variable {r : ℝ → ℝ}

/-- A rounded sequence of positive numbers is positive: its weights are nonnegative with sum one. -/
lemma cornerPath_pos (hr : IsRamp r) {g : ℤ → ℝ} (hg : ∀ k, 0 < g k) (t : ℝ) :
    0 < cornerPath r g t := by
  set k := round t
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_sub_round t)
  set u := t - (k : ℝ)
  set A := r u - u
  set B := r u
  have hA : 0 ≤ A := sub_nonneg.2 (hr.le_self u)
  have hB : 0 ≤ B := hr.nonneg u
  have hC : 0 ≤ 1 - A - B := by
    rcases (show u = 1 / 2 ∨ u < 1 / 2 from h2.eq_or_lt) with e | e
    · have := hr.of_ge (s := u) (by linarith); simp only [A, B, this]; linarith
    rcases (show u = -(1 / 2) ∨ -(1 / 2) < u from h1.eq_or_lt'.imp_left id) with e' | e'
    · have := hr.of_le u (by linarith); simp only [A, B, this]; linarith
    have := hr.lt_half e
    have := hr.sub_lt_half e'
    simp only [A, B]; linarith
  have he : cornerPath r g t = A * g (k - 1) + (1 - A - B) * g k + B * g (k + 1) := by
    simp only [cornerPath, cornerPiece, smul_eq_mul, A, B, u]; ring
  rw [he]
  have hpos := lt_min (hg (k - 1)) (lt_min (hg k) (hg (k + 1)))
  set mn := min (g (k - 1)) (min (g k) (g (k + 1)))
  calc 0 < mn := hpos
    _ = A * mn + (1 - A - B) * mn + B * mn := by ring
    _ ≤ _ := by
      gcongr
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)

/-- A linear coordinate of a rounded polygon is the rounded sequence of that coordinate. -/
lemma realDot_cornerPath (r : ℝ → ℝ) (a : ℤ × ℤ) (P : ℤ → ℤ × ℤ) (t : ℝ) :
    realDot a (cornerPath r (fun k => Mosaic.latticePoint (P k)) t) =
      cornerPath r (fun k => (dot a (P k) : ℝ)) t := by
  simp only [cornerPath, cornerPiece, realDot_add, realDot_sub, realDot_smul, realDot_latticePoint,
    smul_eq_mul]

/-- Two steps of a staircase never cancel in a rounded corner. -/
lemma IsFrame.realDot_height {a b : ℤ × ℤ} (h : IsFrame a b) :
    realDot (a + b) (Mosaic.latticePoint a) = 1 ∧ realDot (a + b) (Mosaic.latticePoint b) = 1 ∧
      realDot (a - b) (Mosaic.latticePoint a) = 1 ∧
      realDot (a - b) (Mosaic.latticePoint b) = -1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.dot_step
  simp only [realDot_latticePoint]
  exact ⟨mod_cast h1, mod_cast h2, mod_cast h3, mod_cast h4⟩

/-- The height and the cross coordinate of a doubled centre in the orbit of `N / 2` are even, and
their halves have odd sum. -/
lemma IsFrame.exists_half {a b N : ℤ × ℤ} (h : IsFrame a b) (h1 : Odd N.1) (h2 : Odd N.2) :
    ∃ H X : ℤ, dot (a + b) N = 2 * H ∧ dot (a - b) N = 2 * X ∧ Odd (H + X) := by
  obtain ⟨ha, hb, h0⟩ := h
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨dot (a + b) N / 2, dot (a - b) N / 2, ?_, ?_, ?_⟩ <;>
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | (simp at h0; done)
    | (simp [dot, Int.odd_iff, hp, hq]; omega)

namespace Cycle

variable {N : ℤ × ℤ}

/-- The interpolation at stage `s` between the rounded polygon of a cycle and the straight line
through `x₀` with the same translation, at unit time per step. -/
def straighten (C : Cycle N) (r : ℝ → ℝ) (x₀ : ℝ × ℝ) (s t : ℝ) : ℝ × ℝ :=
  (1 - s) • cornerPath r (fun k => Mosaic.latticePoint (C.point k)) t +
    s • (x₀ + (t / C.length) • Mosaic.latticePoint C.shift)

/-- The interpolation starts at the rounded polygon. -/
lemma straighten_zero (C : Cycle N) (r : ℝ → ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    C.straighten r x₀ 0 t = cornerPath r (fun k => Mosaic.latticePoint (C.point k)) t := by
  simp [straighten]

/-- The interpolation ends at the straight line. -/
lemma straighten_one (C : Cycle N) (r : ℝ → ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    C.straighten r x₀ 1 t = x₀ + (t / C.length) • Mosaic.latticePoint C.shift := by
  simp [straighten]

/-- The interpolation repeats up to the translation. -/
lemma straighten_add_length (C : Cycle N) (r : ℝ → ℝ) (x₀ : ℝ × ℝ) (s t : ℝ) :
    C.straighten r x₀ s (t + C.length) =
      C.straighten r x₀ s t + Mosaic.latticePoint C.shift := by
  have hL : (C.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.length_pos.ne'
  have := cornerPath_add_period (r := r) (P := fun k => Mosaic.latticePoint (C.point k))
    (L := C.length) (v := Mosaic.latticePoint C.shift)
    (fun k => by rw [C.periodic, Mosaic.latticePoint_add]) t
  rw [Int.cast_natCast] at this
  rw [straighten, straighten, this, add_div, div_self hL]
  module

/-- The interpolation is smooth in both variables. -/
lemma contDiff_straighten (C : Cycle N) (hr : IsRamp r) (x₀ : ℝ × ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => C.straighten r x₀ p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).smul
      ((contDiff_cornerPath_curve hr _).comp contDiff_snd)).add
    (contDiff_fst.smul (contDiff_const.add ((contDiff_snd.div_const _).smul contDiff_const)))

/-- A staircase may be straightened, through curves with nowhere vanishing velocity, without a
point meeting another one modulo the periods or a centre of a cell in the orbit of `N / 2`. -/
theorem exists_straighten {C : Cycle N} (hr : IsRamp r) (h1 : Odd N.1) (h2 : Odd N.2)
    (hC : C.IsStaircase) :
    ∃ x₀ : ℝ × ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t t' v, Cong N v 0 →
        C.straighten r x₀ s t = C.straighten r x₀ s t' + Mosaic.latticePoint v →
        ∃ k : ℤ, t = t' + k * C.length) ∧
      (∀ t v, Cong N v 0 → C.straighten r x₀ s t ≠
        (1 / 2 : ℝ) • Mosaic.latticePoint N + Mosaic.latticePoint v) ∧
      ∀ t, deriv (C.straighten r x₀ s) t ≠ 0 := by
  obtain ⟨a, b, hF, hs⟩ := hC
  have hn : (0 : ℝ) < C.length := Nat.cast_pos.2 C.length_pos
  set W := dot (a - b) C.shift
  set h₀ := dot (a + b) (C.point 0)
  set L := cornerPath r fun k => Mosaic.latticePoint (C.point k)
  -- the height runs at unit speed
  have hheight : ∀ t, realDot (a + b) (L t) = h₀ + t := fun t => by
    rw [realDot_cornerPath]
    have e : ∀ k : ℤ, dot (a + b) (C.point k) = h₀ + k := fun k => by
      simpa using dot_height hF hs 0 k
    simp only [cornerPath, cornerPiece, e, smul_eq_mul]
    push_cast
    ring
  -- the cross coordinate of the puncture orbit
  obtain ⟨H₀, X₀, hH₀, hX₀, hodd⟩ := hF.exists_half h1 h2
  let τ : ℤ × ℤ → ℤ := fun v => H₀ + dot (a + b) v - h₀
  let X : ℤ × ℤ → ℤ := fun v => X₀ + dot (a - b) v
  let D : ℤ × ℤ → ℤ := fun v => dot (a - b) (C.point (τ v)) - X v
  let K : ℤ × ℤ → ℤ := fun v => τ v * W - C.length * X v
  have hD : ∀ v, Odd (D v) := fun v => by
    obtain ⟨e, he⟩ := hodd
    obtain ⟨f, hf⟩ := even_dot_add_dot a b (C.point (τ v))
    obtain ⟨g, hg⟩ := even_dot_add_dot a b v
    have := dot_height hF hs 0 (τ v)
    rw [zero_add] at this
    refine ⟨f - e - g - 1, ?_⟩
    simp only [D, X, τ] at *
    omega
  have hsep : ∀ u v, Cong N u 0 → Cong N v 0 → D u < 0 → 0 < D v → K u < K v := by
    intro u v hu hv hDu hDv
    have hne : ∀ k : ℤ, ¬(τ u - τ v = k * C.length ∧ u - v = k • C.shift) := fun k hk => by
      have hd : dot (a - b) (u - v) = k * W := by rw [hk.2, dot_smul]
      have := C.point_add_mul (τ v) k
      rw [← hk.1, add_sub_cancel] at this
      simp only [D, X, this, dot_add, dot_smul] at hDu hDv
      rw [dot_sub] at hd
      simp only [W] at *
      omega
    have hm : dot (a + b) (u - v) = τ u - τ v := by simp only [τ, dot_sub]; ring
    have hg : C.sideGap a b (τ u - τ v) (u - v) (τ v) < 0 := by
      simp only [sideGap, add_sub_cancel, dot_sub]
      simp only [D, X] at hDu hDv
      omega
    rcases sideGap_pos_or_neg hF hs (by simpa using hu.sub hv) hm hne with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (h (τ v)) hg.not_gt
    · simp only [K, X]
      rw [dot_sub] at h
      simp only [W] at *
      linarith
  -- centres lie on both sides
  have hfar : ∀ M : ℤ, Cong N ((M * (N.1 * N.2)) • (a - b)) 0 ∧
      D ((M * (N.1 * N.2)) • (a - b)) = D 0 - 2 * M * (N.1 * N.2) := fun M => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [dvd_mul_of_dvd_left, dvd_mul_of_dvd_right]
    · simp [dvd_mul_of_dvd_left, dvd_mul_of_dvd_right]
    · obtain ⟨e1, e2, e3, e4⟩ := hF.dot_step
      simp only [D, X, τ, dot_smul, dot_sub, e1, e2, e3, e4]
      have : dot (a + b) 0 = 0 ∧ dot (a - b) 0 = 0 := by simp [dot]
      simp [this.1, this.2]
      ring
  have hNN : (N.1 * N.2) * (N.1 * N.2) ≥ 1 := by
    obtain ⟨p, hp⟩ := h1
    obtain ⟨q, hq⟩ := h2
    have : N.1 * N.2 ≠ 0 := mul_ne_zero (by omega) (by omega)
    nlinarith [mul_self_pos.2 this]
  obtain ⟨u₀, hu₀, hDu₀⟩ : ∃ u, Cong N u 0 ∧ D u < 0 := by
    refine ⟨_, (hfar ((|D 0| + 1) * (N.1 * N.2))).1, ?_⟩
    rw [(hfar _).2]
    nlinarith [le_abs_self (D 0), abs_nonneg (D 0),
      mul_le_mul_of_nonneg_left hNN (show (0 : ℤ) ≤ |D 0| + 1 by positivity)]
  obtain ⟨v₀, hv₀, hDv₀⟩ : ∃ v, Cong N v 0 ∧ 0 < D v := by
    refine ⟨_, (hfar (-(|D 0| + 1) * (N.1 * N.2))).1, ?_⟩
    rw [(hfar _).2]
    nlinarith [neg_abs_le (D 0), abs_nonneg (D 0),
      mul_le_mul_of_nonneg_left hNN (show (0 : ℤ) ≤ |D 0| + 1 by positivity)]
  obtain ⟨Kmax, ⟨u₁, hu₁, hDu₁, rfl⟩, hmax⟩ :=
    Int.exists_greatest_of_bdd (P := fun z => ∃ u, Cong N u 0 ∧ D u < 0 ∧ z = K u)
      ⟨K v₀, fun z ⟨u, hu, hDu, hz⟩ => hz ▸ (hsep u v₀ hu hv₀ hDu hDv₀).le⟩
      ⟨K u₀, u₀, hu₀, hDu₀, rfl⟩
  set Y : ℝ := -((K u₁ : ℝ) + 1 / 2) / C.length
  obtain ⟨e1, e2, e3, e4⟩ := hF.realDot_height
  set x₀ : ℝ × ℝ := (((h₀ : ℝ) + Y) / 2) • Mosaic.latticePoint a +
    (((h₀ : ℝ) - Y) / 2) • Mosaic.latticePoint b
  have hhgt : ∀ s t, realDot (a + b) (C.straighten r x₀ s t) = h₀ + t := fun s t => by
    simp only [straighten, x₀, realDot_add, realDot_smul, e1, e2, realDot_latticePoint,
      dot_height_shift hF hs]
    rw [show cornerPath r (fun k => Mosaic.latticePoint (C.point k)) t = L t from rfl, hheight]
    field_simp
    push_cast
    ring
  have hcross : ∀ s t, realDot (a - b) (C.straighten r x₀ s t) =
      (1 - s) * cornerPath r (fun k => (dot (a - b) (C.point k) : ℝ)) t +
        s * (Y + t / C.length * W) := fun s t => by
    simp only [straighten, x₀, realDot_add, realDot_smul, e3, e4, realDot_latticePoint,
      realDot_cornerPath, W]
    ring
  refine ⟨x₀, fun s hs' => ⟨fun t t' v hv he => ?_, fun t v hv he => ?_, fun t he => ?_⟩⟩
  · -- different times at congruent points
    have hh := congrArg (realDot (a + b)) he
    rw [realDot_add, hhgt, hhgt, realDot_latticePoint] at hh
    set m := dot (a + b) v with hm
    have ht : t = t' + m := by linarith
    by_contra hk
    push Not at hk
    have hne : ∀ k : ℤ, ¬(m = k * C.length ∧ v = k • C.shift) := fun k h => by
      refine hk k ?_
      rw [ht, h.1]; push_cast; ring
    have hc := congrArg (realDot (a - b)) he
    rw [realDot_add, hcross, hcross, realDot_latticePoint] at hc
    have hgap : cornerPath r (fun k => (C.sideGap a b m v k : ℝ)) t' =
        cornerPath r (fun k => (dot (a - b) (C.point k) : ℝ)) (t' + m) -
          cornerPath r (fun k => (dot (a - b) (C.point k) : ℝ)) t' - (dot (a - b) v : ℝ) := by
      simp only [cornerPath, cornerPiece, round_add_intCast, sideGap, dot_sub, smul_eq_mul]
      rw [show round t' - 1 + m = round t' + m - 1 by ring,
        show round t' + 1 + m = round t' + m + 1 by ring]
      push_cast
      ring_nf
    rw [ht] at hc
    have key : (1 - s) * cornerPath r (fun k => (C.sideGap a b m v k : ℝ)) t' +
        s * ((m * W - C.length * dot (a - b) v : ℤ) / (C.length : ℝ)) = 0 := by
      rw [hgap]
      push_cast
      field_simp at hc ⊢
      linear_combination hc
    rcases sideGap_pos_or_neg hF hs hv rfl hne with ⟨hp, hl⟩ | ⟨hp, hl⟩
    · have A := cornerPath_pos hr (g := fun k => (C.sideGap a b m v k : ℝ))
        (fun k => by exact_mod_cast hp k) t'
      have B : (0 : ℝ) < ((m * W - C.length * dot (a - b) v : ℤ) : ℝ) / C.length :=
        div_pos (by exact_mod_cast (show (0 : ℤ) < _ by linarith)) hn
      nlinarith [mul_nonneg (sub_nonneg.2 hs'.2) A.le, mul_nonneg hs'.1 B.le,
        mul_pos A B, hs'.1, hs'.2]
    · have A := cornerPath_pos hr (g := fun k => -(C.sideGap a b m v k : ℝ))
        (fun k => neg_pos.2 (by exact_mod_cast hp k)) t'
      have hneg : cornerPath r (fun k => -(C.sideGap a b m v k : ℝ)) t' =
          -cornerPath r (fun k => (C.sideGap a b m v k : ℝ)) t' := by
        simp only [cornerPath, cornerPiece, smul_eq_mul]; ring
      rw [hneg] at A
      have B : ((m * W - C.length * dot (a - b) v : ℤ) : ℝ) / C.length < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast (show _ < (0 : ℤ) by linarith)) hn
      nlinarith [mul_nonneg (sub_nonneg.2 hs'.2) A.le, mul_nonneg hs'.1 (neg_nonneg.2 B.le),
        mul_pos A (neg_pos.2 B), hs'.1, hs'.2]
  · -- the puncture is avoided
    have hh := congrArg (realDot (a + b)) he
    rw [realDot_add, realDot_smul, hhgt, realDot_latticePoint, realDot_latticePoint, hH₀] at hh
    have ht : t = (τ v : ℤ) := by
      simp only [τ]; push_cast at hh ⊢; linarith
    have hc := congrArg (realDot (a - b)) he
    rw [realDot_add, realDot_smul, hcross, realDot_latticePoint, realDot_latticePoint, hX₀, ht]
      at hc
    set p : ℤ → ℤ := fun k => dot (a - b) (C.point k)
    have hstep : ∀ k, |p (k + 1) - p k| ≤ 1 := fun k => by
      obtain ⟨-, -, d1, d2⟩ := hF.dot_step
      simp only [p]
      rw [← dot_sub]
      rcases hs k with h | h <;> rw [h] <;> simp [d1, d2]
    have hL : |cornerPath r (fun k => (dot (a - b) (C.point k) : ℝ)) (τ v : ℤ) - p (τ v)| ≤
        1 / 2 := by
      have q1 := abs_le.1 (hstep (τ v))
      have q2 := abs_le.1 (hstep (τ v - 1))
      rw [sub_add_cancel] at q2
      have r0 := hr.nonneg 0
      have r1 := hr.le_quarter 0 (by norm_num)
      simp only [cornerPath, round_intCast, cornerPiece, smul_eq_mul, sub_self, zero_mul, p,
        add_zero, add_sub_cancel_left]
      rw [abs_le]
      have d1 : ((dot (a - b) (C.point (τ v + 1)) : ℝ) - dot (a - b) (C.point (τ v)) -
          ((dot (a - b) (C.point (τ v)) : ℝ) - dot (a - b) (C.point (τ v - 1)))) ≤ 2 := by
        exact_mod_cast (show p (τ v + 1) - p (τ v) - (p (τ v) - p (τ v - 1)) ≤ 2 by omega)
      have d2 : -2 ≤ ((dot (a - b) (C.point (τ v + 1)) : ℝ) - dot (a - b) (C.point (τ v)) -
          ((dot (a - b) (C.point (τ v)) : ℝ) - dot (a - b) (C.point (τ v - 1)))) := by
        exact_mod_cast (show -2 ≤ p (τ v + 1) - p (τ v) - (p (τ v) - p (τ v - 1)) by omega)
      constructor <;> nlinarith
    obtain ⟨hL1, hL2⟩ := abs_le.1 hL
    set Lv := cornerPath r (fun k => (dot (a - b) (C.point k) : ℝ)) (τ v : ℤ)
    have hpD : (p (τ v) : ℝ) = (D v : ℝ) + (X v : ℝ) := by simp [D, p]
    have hXv : (X v : ℝ) = (X₀ : ℝ) + (dot (a - b) v : ℝ) := by simp [X]
    have hline : Y + ((τ v : ℤ) : ℝ) / C.length * W - X v =
        ((K v : ℝ) - K u₁ - 1 / 2) / C.length := by
      simp only [Y, K]
      field_simp
      push_cast
      ring
    push_cast at hc
    have hzero : (1 - s) * (Lv - X v) + s * (((K v : ℝ) - K u₁ - 1 / 2) / C.length) = 0 := by
      rw [← hline, hXv]
      linear_combination hc
    obtain ⟨d, hd⟩ := hD v
    rcases lt_or_gt_of_ne (show D v ≠ 0 by omega) with hneg | hpos
    · have hK : (K v : ℝ) ≤ K u₁ := by exact_mod_cast hmax _ ⟨v, hv, hneg, rfl⟩
      have hD1 : (D v : ℝ) ≤ -1 := by exact_mod_cast (show D v ≤ -1 by omega)
      have A : Lv - X v ≤ -(1 / 2) := by linarith
      have B : ((K v : ℝ) - K u₁ - 1 / 2) / C.length < 0 := div_neg_of_neg_of_pos (by linarith) hn
      nlinarith [mul_nonneg (sub_nonneg.2 hs'.2) (show 0 ≤ -(Lv - X v) by linarith),
        mul_nonneg hs'.1 (neg_nonneg.2 B.le), hs'.1, hs'.2]
    · have hK : (K u₁ : ℝ) + 1 ≤ K v := by
        exact_mod_cast (show K u₁ + 1 ≤ K v from hsep u₁ v hu₁ hv hDu₁ hpos)
      have hD1 : (1 : ℝ) ≤ D v := by exact_mod_cast (show 1 ≤ D v by omega)
      have A : 1 / 2 ≤ Lv - X v := by linarith
      have B : 0 < ((K v : ℝ) - K u₁ - 1 / 2) / C.length := div_pos (by linarith) hn
      nlinarith [mul_nonneg (sub_nonneg.2 hs'.2) (show 0 ≤ Lv - X v by linarith),
        mul_nonneg hs'.1 B.le, hs'.1, hs'.2]
  · -- the velocity has height one
    have hd : DifferentiableAt ℝ (C.straighten r x₀ s) t :=
      (((C.contDiff_straighten hr x₀).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)) t
    let φ : ℝ × ℝ →L[ℝ] ℝ := (((a + b).1 : ℤ) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (((a + b).2 : ℤ) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have h1 := (φ.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    have h2 : (φ : ℝ × ℝ → ℝ) ∘ C.straighten r x₀ s = fun x => (h₀ : ℝ) + x :=
      funext fun x => by rw [← hhgt s x]; simp [φ, realDot]
    rw [h2, he, map_zero] at h1
    simp at h1

end Cycle

end Canon.Skein.Torus.Lattice
