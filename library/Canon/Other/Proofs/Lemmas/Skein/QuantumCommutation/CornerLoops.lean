import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Smoothings

/-!
# The mixed smoothings of the axes of a pillowcase

The squares of the grid of a pillowcase, with rounded vertices, give loops around its four removed
points. Smoothing the two crossings of the axes differently gives the loops around two opposite
removed points, so its skein is the product of their skeins.

## Main definitions

* `Canon.QuantumCommutation.cornerPath`: the rounded square around `(iπ, jπ)`.

## Main results

* `Canon.QuantumCommutation.IsPillowMap.mk_isSmoothed_mixed`
-/

noncomputable section

open Real Set Function Module
open scoped Manifold ContDiff Topology

namespace Canon.QuantumCommutation

open Skein Skein.Torus

lemma PillowRel.trans {u v w : ℝ × ℝ} (h : PillowRel u v) (h' : PillowRel v w) : PillowRel u w := by
  obtain ⟨a, b, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := h <;> obtain ⟨c, d, ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩⟩ := h'
  · exact ⟨a + c, b + d, .inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · exact ⟨a + c, b + d, .inr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · exact ⟨a - c, b - d, .inr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · exact ⟨a - c, b - d, .inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

/-- The coordinates along the diagonals of a point running around a square with rounded
vertices. -/
def squareWave (τ : ℝ) : ℝ := zigzag (mul_pos four_pos pi_pos) τ - 2 * π

lemma one_lt_four_pi : (1 : ℝ) < 4 * π := by linarith [pi_gt_three]

lemma contDiff_squareWave : ContDiff ℝ ∞ squareWave :=
  (contDiff_zigzag _ one_lt_four_pi).sub contDiff_const

lemma squareWave_add_four_pi (τ : ℝ) : squareWave (τ + 4 * π) = -squareWave τ := by
  simp only [squareWave, zigzag_add_half _ one_lt_four_pi]; ring

lemma squareWave_of_abs_le {r : ℝ} (hr : |r| ≤ 2 * π) : squareWave r = cornerDist r - 2 * π := by
  rw [squareWave, zigzag_eq_of_mem _ (by linarith)]

lemma squareWave_add_two_pi {r : ℝ} (hr : |r| ≤ 2 * π - 1 / 8) : squareWave (r + 2 * π) = r := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hr
  rw [squareWave, zigzag_eq_abs _ one_lt_four_pi] <;> rw [abs_of_nonneg (by linarith)] <;> linarith

lemma cornerDist_mem {r : ℝ} (hr : |r| ≤ π) : |r| ≤ cornerDist r ∧ cornerDist r ≤ π := by
  refine ⟨(abs_le_sqrt ?_).trans_eq rfl, ?_⟩
  · linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * modelScale ^ 2)
      (bend_nonneg ((r / modelScale) ^ 2))]
  · rcases lt_or_ge |r| (1 / 8) with h | h
    · linarith [cornerDist_le h, pi_gt_three]
    · rwa [cornerDist_eq_abs h]

/-- The diagonal coordinates of the rounded square. -/
def squarePoint (τ : ℝ) : ℝ × ℝ := (squareWave τ, squareWave (τ + 2 * π))

lemma squarePoint_add_four_pi (τ : ℝ) : squarePoint (τ + 4 * π) = -squarePoint τ := by
  simp only [squarePoint, squareWave_add_four_pi, Prod.neg_mk, add_right_comm τ (4 * π) (2 * π)]

lemma squarePoint_add_eight_pi (τ : ℝ) (n : ℤ) : squarePoint (τ + n * (8 * π)) = squarePoint τ := by
  have h : Periodic squarePoint (8 * π) := fun τ => by
    rw [show τ + 8 * π = τ + 4 * π + 4 * π by ring, squarePoint_add_four_pi,
      squarePoint_add_four_pi, neg_neg]
  exact h.int_mul n τ

lemma squarePoint_add_int_mul (τ : ℝ) (n : ℤ) :
    squarePoint (τ + n * (4 * π)) = squarePoint τ ∨
      squarePoint (τ + n * (4 * π)) = -squarePoint τ := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · left
    rw [← squarePoint_add_eight_pi τ k]
    push_cast; ring_nf
  · right
    rw [← squarePoint_add_four_pi, ← squarePoint_add_eight_pi (τ + 4 * π) k]
    push_cast; ring_nf

/-- Up to the central symmetry the point is next to one of two vertices. -/
lemma exists_squarePoint (τ : ℝ) : ∃ r ∈ Ico (-π) π, ∃ n : ℤ,
    (τ = r + n * (4 * π) ∧ (squarePoint τ = (cornerDist r - 2 * π, r) ∨
        squarePoint τ = (-(cornerDist r - 2 * π), -r))) ∨
      (τ = r + 2 * π + n * (4 * π) ∧ (squarePoint τ = (r, 2 * π - cornerDist r) ∨
        squarePoint τ = (-r, -(2 * π - cornerDist r)))) := by
  have hπ := pi_gt_three
  set r := toIcoMod two_pi_pos (-π) τ
  set n := toIcoDiv two_pi_pos (-π) τ
  have hr : r ∈ Ico (-π) π := by
    have := toIcoMod_mem_Ico two_pi_pos (-π) τ
    rwa [show -π + 2 * π = π by ring] at this
  have e : τ = r + n * (2 * π) := by simp [r, n, ← zsmul_eq_mul]
  have h : |r| ≤ π := abs_le.2 ⟨hr.1, hr.2.le⟩
  have k₁ : squarePoint r = (cornerDist r - 2 * π, r) := by
    rw [squarePoint, squareWave_of_abs_le (by linarith), squareWave_add_two_pi (by linarith)]
  have k₂ : squarePoint (r + 2 * π) = (r, 2 * π - cornerDist r) := by
    rw [squarePoint, squareWave_add_two_pi (by linarith),
      show r + 2 * π + 2 * π = r + 4 * π by ring, squareWave_add_four_pi,
      squareWave_of_abs_le (by linarith), neg_sub]
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · have e' : τ = r + k * (4 * π) := by rw [e, hk]; push_cast; ring
    exact ⟨r, hr, k, .inl ⟨e', by
      simpa only [← e', k₁, Prod.neg_mk] using squarePoint_add_int_mul r k⟩⟩
  · have e' : τ = r + 2 * π + k * (4 * π) := by rw [e, hk]; push_cast; ring
    exact ⟨r, hr, k, .inr ⟨e', by
      simpa only [← e', k₂, Prod.neg_mk] using squarePoint_add_int_mul (r + 2 * π) k⟩⟩

/-- The horizontal coordinate in `[0, 2π]` of the rounded square. -/
def squareX (τ : ℝ) : ℝ := π + ((squarePoint τ).1 + (squarePoint τ).2) / 2

/-- The vertical coordinate in `[0, 2π]` of the rounded square. -/
def squareY (τ : ℝ) : ℝ := π + ((squarePoint τ).1 - (squarePoint τ).2) / 2

lemma squareX_add_four_pi (τ : ℝ) : squareX (τ + 4 * π) = 2 * π - squareX τ := by
  simp only [squareX, squarePoint_add_four_pi, Prod.fst_neg, Prod.snd_neg]; ring

lemma squareY_add_four_pi (τ : ℝ) : squareY (τ + 4 * π) = 2 * π - squareY τ := by
  simp only [squareY, squarePoint_add_four_pi, Prod.fst_neg, Prod.snd_neg]; ring

lemma square_bounds (τ : ℝ) :
    squareX τ ∈ Icc 0 (2 * π) ∧ squareY τ ∈ Icc 0 (2 * π) ∧
      ¬(squareX τ = π ∧ squareY τ = π) ∧
      ¬((squareX τ = 0 ∨ squareX τ = 2 * π) ∧ (squareY τ = 0 ∨ squareY τ = 2 * π)) := by
  have hπ := pi_gt_three
  obtain ⟨r, hr, n, ⟨-, h | h⟩ | ⟨-, h | h⟩⟩ := exists_squarePoint τ <;>
  obtain ⟨hc₁, hc₂⟩ := cornerDist_mem (abs_le.2 ⟨hr.1, hr.2.le⟩) <;>
  have hc := cornerDist_pos r <;>
  obtain ⟨hr₁, hr₂⟩ := abs_le.1 hc₁ <;>
  simp only [squareX, squareY, h, mem_Icc] <;>
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => by linarith,
      fun ⟨a, b⟩ => ?_⟩ <;> rcases a with a | a <;> rcases b with b | b <;> linarith

/-- The rounded square determines its parameter. -/
lemma exists_int_of_squarePoint_eq {τ τ' : ℝ}
    (h : squarePoint τ = squarePoint τ' ∨ squarePoint τ = -squarePoint τ') :
    ∃ k : ℤ, τ' = τ + k * (4 * π) := by
  have hπ := pi_gt_three
  obtain ⟨r, hr, n, e⟩ := exists_squarePoint τ
  obtain ⟨r', hr', n', e'⟩ := exists_squarePoint τ'
  obtain ⟨hc₁, hc₂⟩ := cornerDist_mem (abs_le.2 ⟨hr.1, hr.2.le⟩)
  obtain ⟨hd₁, hd₂⟩ := cornerDist_mem (abs_le.2 ⟨hr'.1, hr'.2.le⟩)
  obtain ⟨hr₁, hr₂⟩ := hr
  obtain ⟨hr'₁, hr'₂⟩ := hr'
  rcases e with ⟨a, e | e⟩ | ⟨a, e | e⟩ <;> rcases e' with ⟨a', e' | e'⟩ | ⟨a', e' | e'⟩ <;>
    rcases h with h | h <;>
    simp only [e, e', Prod.neg_mk, neg_neg, Prod.ext_iff, neg_inj] at h <;>
    first
    | linarith [h.1, h.2]
    | (refine ⟨n' - n, ?_⟩; push_cast; linarith [h.1, h.2])

/-- The rounded square around `(iπ, jπ)`, for signs `i` and `j`, in the pillowcase a loop around
that point. -/
def cornerPath (i j : ℤ) (t : ℝ) : ℝ × ℝ := (i * squareX (4 * π * t), j * squareY (4 * π * t))

lemma contDiff_cornerPath (i j : ℤ) : ContDiff ℝ ∞ (cornerPath i j) := by
  have h : ContDiff ℝ ∞ squareWave := contDiff_squareWave
  unfold cornerPath squareX squareY squarePoint
  fun_prop

lemma hasDerivAt_squareWave_odd {r : ℝ} (hr : |r| ≤ π) (n : ℤ) :
    ∃ e : ℝ, e ≠ 0 ∧ HasDerivAt squareWave e (r + 2 * π + n * (4 * π)) := by
  have hπ := pi_gt_three
  have hev : ∀ᶠ u in 𝓝 (r + 2 * π + n * (4 * π)),
      squareWave u = (squarePoint (u - 2 * π)).2 ∧ |u - 2 * π - n * (4 * π)| < 2 * π - 1 / 8 :=
    Filter.Eventually.mono ((isOpen_lt (f := fun u : ℝ => |u - 2 * π - n * (4 * π)|) (by fun_prop)
      continuous_const).mem_nhds (show
      |r + 2 * π + n * (4 * π) - 2 * π - n * (4 * π)| < 2 * π - 1 / 8 by
        rw [show r + 2 * π + n * (4 * π) - 2 * π - n * (4 * π) = r by ring]; linarith))
      fun u hu => ⟨by simp [squarePoint], hu⟩
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · refine ⟨1, one_ne_zero, ((hasDerivAt_id _).sub_const
      (2 * π + ((2 * k : ℤ) : ℝ) * (4 * π))).congr_of_eventuallyEq ?_⟩
    filter_upwards [hev] with u ⟨h, hu⟩
    rw [h, show u - 2 * π = (u - 2 * π - ((2 * k : ℤ) : ℝ) * (4 * π)) + k * (8 * π) by
      push_cast; ring, squarePoint_add_eight_pi, squarePoint, squareWave_add_two_pi hu.le]
    simp only [id]; ring
  · refine ⟨-1, by norm_num, (((hasDerivAt_id _).sub_const
      (2 * π + ((2 * k + 1 : ℤ) : ℝ) * (4 * π))).neg).congr_of_eventuallyEq ?_⟩
    filter_upwards [hev] with u ⟨h, hu⟩
    rw [h, show u - 2 * π = (u - 2 * π - ((2 * k + 1 : ℤ) : ℝ) * (4 * π)) + 4 * π + k * (8 * π) by
      push_cast; ring, squarePoint_add_eight_pi, squarePoint_add_four_pi, squarePoint,
      Prod.snd_neg, squareWave_add_two_pi hu.le]
    simp only [Pi.neg_apply, id]; ring

lemma sign_cast {i : ℤ} (hi : i = 1 ∨ i = -1) : (i : ℝ) * i = 1 := by
  rcases hi with rfl | rfl <;> norm_num

variable {i j : ℤ}

theorem isPillowPath_cornerPath (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) :
    IsPillowPath (cornerPath i j) := by
  have hπ := pi_gt_three
  have hii := sign_cast hi
  have hjj := sign_cast hj
  refine ⟨contDiff_cornerPath i j, fun t => ?_, fun t => ?_, fun s t => ?_, fun t h0 => ?_⟩
  · rw [mem_pillowDomain_iff]
    rintro m n ⟨hm, hn⟩
    obtain ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩, hc, -⟩ := square_bounds (4 * π * t)
    have half : ∀ {l m : ℤ} {x : ℝ}, l = 1 ∨ l = -1 → 0 ≤ x → x ≤ 2 * π →
        l * x = (2 * m + 1) * π → x = π := by
      intro l m x hl h₀ h₁ e
      have e' : x = ((l * (2 * m + 1) : ℤ) : ℝ) * π := by
        push_cast; linear_combination (l : ℝ) * e - x * sign_cast hl
      have a : 0 ≤ l * (2 * m + 1) := by
        have : (0 : ℝ) ≤ ((l * (2 * m + 1) : ℤ) : ℝ) := by nlinarith
        exact_mod_cast this
      have b : l * (2 * m + 1) ≤ 2 := by
        have : ((l * (2 * m + 1) : ℤ) : ℝ) ≤ 2 := by nlinarith
        exact_mod_cast this
      have : l * (2 * m + 1) = 1 := by rcases hl with rfl | rfl <;> omega
      rw [e', this]; simp
    exact hc ⟨half hi hx₀ hx₁ hm, half hj hy₀ hy₁ hn⟩
  · obtain ⟨a, rfl⟩ : Odd i := by rcases hi with rfl | rfl <;> decide
    obtain ⟨b, rfl⟩ : Odd j := by rcases hj with rfl | rfl <;> decide
    refine ⟨a, b, .inr ⟨?_, ?_⟩⟩ <;>
      simp only [cornerPath, show 4 * π * (t + 1) = 4 * π * t + 4 * π by ring,
        squareX_add_four_pi, squareY_add_four_pi] <;> push_cast <;> ring
  · rintro ⟨m, n, h⟩
    obtain ⟨⟨ax₀, ax₁⟩, ⟨ay₀, ay₁⟩, -, -⟩ := square_bounds (4 * π * s)
    obtain ⟨⟨bx₀, bx₁⟩, ⟨by₀, by₁⟩, -, -⟩ := square_bounds (4 * π * t)
    have trans : ∀ {l m : ℤ} {x y : ℝ}, l = 1 ∨ l = -1 → x ∈ Icc 0 (2 * π) → y ∈ Icc 0 (2 * π) →
        l * x = l * y + m * (4 * π) → x = y := by
      intro l m x y hl hx hy e
      have hm : m = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 4 * π) (by
        rw [abs_lt]
        rcases hl with rfl | rfl <;> push_cast at e <;> constructor <;>
          linarith [hx.1, hx.2, hy.1, hy.2])
      subst hm
      linear_combination (l : ℝ) * e - (x - y) * sign_cast hl
    have refl : ∀ {l m : ℤ} {x y : ℝ}, l = 1 ∨ l = -1 → x ∈ Icc 0 (2 * π) → y ∈ Icc 0 (2 * π) →
        l * x = 2 * π - l * y + m * (4 * π) → x = 2 * π - y := by
      intro l m x y hl hx hy e
      have hm : l * (2 * m + 1) - 1 = 0 := by
        have : |((l * (2 * m + 1) - 1 : ℤ) : ℝ) * (2 * π)| < 4 * π := by
          rw [show ((l * (2 * m + 1) - 1 : ℤ) : ℝ) * (2 * π) = x + y - 2 * π by
            push_cast; linear_combination -(l : ℝ) * e + (x + y) * sign_cast hl, abs_lt]
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
        rw [show (4 : ℝ) * π = 2 * (2 * π) by ring, abs_mul, abs_of_pos two_pi_pos,
          mul_lt_mul_iff_left₀ two_pi_pos] at this
        have h2 : |l * (2 * m + 1) - 1| < 2 := by exact_mod_cast this
        rw [abs_lt] at h2
        rcases hl with rfl | rfl <;> omega
      have hm' : (l : ℝ) * (2 * m + 1) - 1 = 0 := by exact_mod_cast hm
      linear_combination (l : ℝ) * e - (x + y) * sign_cast hl + (2 * π) * hm'
    have hsd : ∀ τ, squarePoint τ = (squareX τ + squareY τ - 2 * π, squareX τ - squareY τ) :=
      fun τ => Prod.ext (by simp only [squareX, squareY]; ring)
        (by simp only [squareX, squareY]; ring)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 4 * π * t = 4 * π * s + k * (4 * π) := by
      refine exists_int_of_squarePoint_eq ?_
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [cornerPath] at h₁ h₂
      · left
        rw [hsd, hsd, trans hi ⟨ax₀, ax₁⟩ ⟨bx₀, bx₁⟩ h₁, trans hj ⟨ay₀, ay₁⟩ ⟨by₀, by₁⟩ h₂]
      · right
        rw [hsd, hsd, refl hi ⟨ax₀, ax₁⟩ ⟨bx₀, bx₁⟩ h₁, refl hj ⟨ay₀, ay₁⟩ ⟨by₀, by₁⟩ h₂,
          Prod.neg_mk]
        congr 1 <;> ring
    exact ⟨k, mul_left_cancel₀ (a := 4 * π) (by positivity) (by linarith)⟩
  · have hV : HasDerivAt (cornerPath i j) 0 t := h0 ▸
      ((contDiff_cornerPath i j).differentiable (by simp) t).hasDerivAt
    have hi' : HasDerivAt (fun u => squareX (4 * π * u)) 0 t := by
      have := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hV).const_mul (i : ℝ)
      simpa [cornerPath, ← mul_assoc, hii] using this
    have hj' : HasDerivAt (fun u => squareY (4 * π * u)) 0 t := by
      have := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hV).const_mul (j : ℝ)
      simpa [cornerPath, ← mul_assoc, hjj] using this
    have hS : HasDerivAt (fun u => squareWave (4 * π * u)) 0 t := by
      refine (((hi'.add hj').sub_const (2 * π)).congr_deriv (by ring)).congr_of_eventuallyEq
        (.of_forall fun u => ?_)
      simp [squareX, squareY, squarePoint]; ring
    have hD : HasDerivAt (fun u => squareWave (4 * π * u + 2 * π)) 0 t := by
      refine ((hi'.sub hj').congr_deriv (by ring)).congr_of_eventuallyEq
        (.of_forall fun u => ?_)
      simp [squareX, squareY, squarePoint]; ring
    obtain ⟨r, hr, n, e⟩ := exists_squarePoint (4 * π * t)
    have hl : HasDerivAt (fun u : ℝ => 4 * π * u) (4 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * π)
    obtain ⟨c, hc, hcd⟩ := hasDerivAt_squareWave_odd (abs_le.2 ⟨hr.1, hr.2.le⟩) n
    rcases e with ⟨e, -⟩ | ⟨e, -⟩
    · have h1 : HasDerivAt squareWave c (4 * π * t + 2 * π) := by
        rwa [e, add_right_comm]
      have h2 : HasDerivAt (fun u => squareWave (4 * π * u + 2 * π)) (c * (4 * π)) t :=
        HasDerivAt.comp (h₂ := squareWave) t h1 (hl.add_const (2 * π))
      exact mul_ne_zero hc (by positivity : (4 * π) ≠ 0) (hD.unique h2).symm
    · have h1 : HasDerivAt squareWave c (4 * π * t) := by rwa [e]
      exact mul_ne_zero hc (by positivity : (4 * π) ≠ 0) (hS.unique (h1.comp t hl)).symm

/-- The points of a rounded square near its vertices on the axes. -/
lemma exists_cornerPath_rel (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) (t : ℝ) :
    ∃ r : ℝ, |r| ≤ π ∧
      (PillowRel (cornerPath i j t) (i * ((cornerDist r + r) / 2), j * ((cornerDist r - r) / 2)) ∨
        PillowRel (cornerPath i j t)
          (i * (2 * π + (r - cornerDist r) / 2), j * ((r + cornerDist r) / 2))) := by
  obtain ⟨r, hr, n, h⟩ := exists_squarePoint (4 * π * t)
  refine ⟨r, abs_le.2 ⟨hr.1, hr.2.le⟩, ?_⟩
  obtain ⟨a, rfl⟩ : Odd i := by rcases hi with rfl | rfl <;> decide
  obtain ⟨b, rfl⟩ : Odd j := by rcases hj with rfl | rfl <;> decide
  rcases h with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> [left; left; right; right] <;>
    simp only [cornerPath, squareX, squareY, h]
  · exact ⟨0, 0, .inl ⟨by push_cast; ring, by push_cast; ring⟩⟩
  · exact ⟨a, b, .inr ⟨by push_cast; ring, by push_cast; ring⟩⟩
  · exact ⟨0, 0, .inl ⟨by push_cast; ring, by push_cast; ring⟩⟩
  · exact ⟨a, b, .inr ⟨by push_cast; ring, by push_cast; ring⟩⟩

lemma cornerPath_div {r : ℝ} (hr : |r| ≤ π) :
    cornerPath i j (r / (4 * π)) =
        (i * ((cornerDist r + r) / 2), j * ((cornerDist r - r) / 2)) ∧
      cornerPath i j ((r + 2 * π) / (4 * π)) =
        (i * (2 * π + (r - cornerDist r) / 2), j * ((r + cornerDist r) / 2)) := by
  have hπ := pi_gt_three
  have h4 : (4 * π) ≠ 0 := by positivity
  simp only [cornerPath, squareX, squareY, squarePoint, mul_div_cancel₀ _ h4,
    squareWave_of_abs_le (hr.trans (by linarith)), squareWave_add_two_pi (hr.trans (by linarith)),
    show r + 2 * π + 2 * π = r + 4 * π by ring, squareWave_add_four_pi]
  constructor <;> congr 1 <;> ring

lemma cornerDist_window {x y : ℝ} (hu : 0 ≤ x) (hw : 0 ≤ y)
    (h : x * y = bend ((x - y) ^ 2)) :
    cornerDist (x * modelScale - y * modelScale) = x * modelScale + y * modelScale := by
  have hm : (0 : ℝ) < modelScale := by norm_num [modelScale]
  have e := (abs_eq_cornerDist_iff (x * modelScale - y * modelScale)
    (x * modelScale + y * modelScale)).2 ?_
  · rw [← e, abs_of_nonneg (by positivity)]
  · rw [show (x * modelScale - y * modelScale + (x * modelScale + y * modelScale)) / 2 / modelScale
        = x
        by field_simp; ring,
      show (x * modelScale - y * modelScale - (x * modelScale + y * modelScale)) / 2 / modelScale =
          -y
        by field_simp; ring,
      show (x * modelScale - y * modelScale) / modelScale = x - y by field_simp]
    linarith

/-- A point of a rounded corner in a window satisfies the equation of its smoothing. -/
lemma corner_equation {r : ℝ} (hr : |r| < 1 / 4) :
    |(cornerDist r + r) / 2 / modelScale| < 1 ∧ |(cornerDist r - r) / 2 / modelScale| < 1 ∧
      (cornerDist r + r) / 2 / modelScale * ((cornerDist r - r) / 2 / modelScale) =
        bend ((r / modelScale) ^ 2) := by
  have hc : cornerDist r < 1 / 4 := by
    rcases lt_or_ge |r| (1 / 8) with h | h
    · linarith [cornerDist_le h]
    · rwa [cornerDist_eq_abs h]
  have hc₀ := cornerDist_pos r
  obtain ⟨hr₁, hr₂⟩ := abs_lt.1 hr
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> simp only [modelScale] <;> linarith
  · rw [abs_lt]; constructor <;> simp only [modelScale] <;> linarith
  · have := (abs_eq_cornerDist_iff r (cornerDist r)).1 (abs_of_pos hc₀)
    rw [show (r + cornerDist r) / 2 = (cornerDist r + r) / 2 by ring,
      show (r - cornerDist r) / 2 / modelScale = -((cornerDist r - r) / 2 / modelScale) by ring]
      at this
    linarith

variable {S T : Set (EuclideanSpace ℝ (Fin 3))}

lemma mem_smoothedSet_window {k : ℤ} (hk : k = 0 ∨ k = 1) {a b x y : ℝ} (hx : |x| < 1)
    (hy : |y| < 1) (hm : !₂[x, y, 0] ∈ if k = 0 then S else T)
    (ha : a = k * (2 * π) + x * modelScale) (hb : b = y * modelScale) :
    (a, b) ∈ smoothedSet S T := by
  refine .inr ⟨k, hk, !₂[x, y, 0], ⟨hm, fun i => ?_⟩, by simp [ha, hb]⟩
  fin_cases i <;> simp [hx, hy]

variable {e : ℤ}

lemma mem_smoothedSet_grid {a b : ℝ} (hg : IsGridPoint (a, b))
    (h : (∃ m : ℤ, 1 / 4 ≤ |a - m * (2 * π)| ∧ |a - m * (2 * π)| ≤ π) ∨
      ∃ m : ℤ, 1 / 4 ≤ |b - m * (2 * π)| ∧ |b - m * (2 * π)| ≤ π) :
    (a, b) ∈ smoothedSet S T := by
  refine .inl ⟨hg, fun ⟨m, n, hm, hn⟩ => ?_⟩
  have far : ∀ (c : ℝ) (k l : ℤ), |c - k * (2 * π)| < 1 / 4 → 1 / 4 ≤ |c - l * (2 * π)| →
      |c - l * (2 * π)| ≤ π → False := fun c k l h₁ h₂ h₃ => by
    have := eq_zero_of_abs_mul_lt two_pi_pos (k := k - l) (by
      rw [abs_le] at h₃; rw [abs_lt] at h₁ ⊢
      push_cast
      constructor <;> linarith [pi_gt_three])
    rw [sub_eq_zero.1 this] at h₁
    linarith
  rcases h with ⟨l, h₁, h₂⟩ | ⟨l, h₁, h₂⟩
  exacts [far a m l hm h₁ h₂, far b n l hn h₁ h₂]

lemma cornerPath_subset_smoothedSet (hi : i = 1 ∨ i = -1) (he : e = 1 ∨ e = -1) (t : ℝ) :
    ∃ v ∈ smoothedSet (slopeModel (-(e : ℝ))) (slopeModel (e : ℝ)),
      PillowRel (cornerPath i (i * e) t) v := by
  have hie : i * e = 1 ∨ i * e = -1 := by
    rcases hi with rfl | rfl <;> rcases he with rfl | rfl <;> simp
  have habs : ∀ {l : ℤ}, l = 1 ∨ l = -1 → |(l : ℝ)| = 1 := fun hl => by
    rcases hl with rfl | rfl <;> norm_num
  have model : ∀ {r u w l : ℝ}, l = 1 ∨ l = -1 → u - w = r / modelScale →
      u * w = bend ((r / modelScale) ^ 2) → ∀ {x y : ℝ}, x = i * u →
      l * y = -(i * w) → !₂[x, y, 0] ∈ slopeModel l := by
    intro r u w l hl hd hab x y hx hy
    refine ⟨?_, by simp⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hy]
    rw [hx, show (i : ℝ) * u + -(i * w) = i * (u - w) by ring, mul_pow, sq (i : ℝ), sign_cast hi,
      one_mul, hd]
    linear_combination (-(i : ℝ) * i) * hab - bend ((r / modelScale) ^ 2) * sign_cast hi
  have hd : ∀ r, (cornerDist r + r) / 2 / modelScale - (cornerDist r - r) / 2 / modelScale =
      r / modelScale := fun r => by ring
  have hecast : (e : ℝ) = 1 ∨ (e : ℝ) = -1 := by exact_mod_cast he
  obtain ⟨r, hr, h | h⟩ := exists_cornerPath_rel hi hie t
  · refine ⟨_, ?_, h⟩
    rcases lt_or_ge |r| (1 / 4) with hs | hs
    · obtain ⟨a, b, hab⟩ := corner_equation hs
      refine mem_smoothedSet_window (k := 0) (.inl rfl)
        (x := i * ((cornerDist r + r) / 2 / modelScale))
        (y := ((i * e : ℤ) : ℝ) * ((cornerDist r - r) / 2 / modelScale)) ?_ ?_ ?_
        (by simp [modelScale]; ring) (by simp [modelScale]; ring)
      · rwa [abs_mul, habs hi, one_mul]
      · rwa [abs_mul, habs hie, one_mul]
      · rw [if_pos rfl]
        refine model (by rcases hecast with h' | h' <;> rw [h'] <;> simp) (hd r) hab rfl ?_
        push_cast
        linear_combination (-(i : ℝ) * ((cornerDist r - r) / 2 / modelScale)) * sign_cast he
    · have hc := cornerDist_eq_abs ((by norm_num : (1 : ℝ) / 8 ≤ 1 / 4).trans hs)
      rcases le_total 0 r with h0 | h0
      · rw [hc, abs_of_nonneg h0, sub_self, zero_div, mul_zero]
        refine mem_smoothedSet_grid (.inl ⟨0, by simp⟩) (.inl ⟨0, ?_⟩)
        rw [Int.cast_zero, zero_mul, sub_zero, abs_mul, habs hi, one_mul,
          show (r + r) / 2 = r by ring]
        exact ⟨hs, hr⟩
      · rw [hc, abs_of_nonpos h0, neg_add_cancel, zero_div, mul_zero]
        refine mem_smoothedSet_grid (.inr ⟨0, by simp⟩) (.inr ⟨0, ?_⟩)
        rw [Int.cast_zero, zero_mul, sub_zero, abs_mul, habs hie, one_mul,
          show (-r - r) / 2 = -r by ring, abs_neg]
        exact ⟨hs, hr⟩
  · rcases lt_or_ge |r| (1 / 4) with hs | hs
    · obtain ⟨a, b, hab⟩ := corner_equation hs
      have h' : PillowRel
          ((i : ℝ) * (2 * π + (r - cornerDist r) / 2), ((i * e : ℤ) : ℝ) * ((r + cornerDist r) / 2))
          (2 * π + (i : ℝ) * ((r - cornerDist r) / 2),
            ((i * e : ℤ) : ℝ) * ((r + cornerDist r) / 2)) := by
        obtain ⟨q, rfl⟩ : Odd i := by rcases hi with rfl | rfl <;> decide
        exact ⟨q, 0, .inl ⟨by push_cast; ring, by simp⟩⟩
      refine ⟨_, ?_, h.trans h'⟩
      refine mem_smoothedSet_window (k := 1) (.inr rfl)
        (x := i * (-((cornerDist r - r) / 2 / modelScale)))
        (y := ((i * e : ℤ) : ℝ) * ((cornerDist r + r) / 2 / modelScale)) ?_ ?_ ?_
        (by simp [modelScale]; ring) (by simp [modelScale]; ring)
      · rwa [abs_mul, habs hi, one_mul, abs_neg]
      · rwa [abs_mul, habs hie, one_mul]
      · rw [if_neg (by norm_num)]
        refine model (r := r) (u := -((cornerDist r - r) / 2 / modelScale))
          (w := -((cornerDist r + r) / 2 / modelScale)) hecast (by rw [← hd r]; ring)
          (by linear_combination hab) rfl ?_
        push_cast
        linear_combination ((i : ℝ) * ((cornerDist r + r) / 2 / modelScale)) * sign_cast he
    · refine ⟨_, ?_, h⟩
      have hc := cornerDist_eq_abs ((by norm_num : (1 : ℝ) / 8 ≤ 1 / 4).trans hs)
      rcases le_total 0 r with h0 | h0
      · rw [hc, abs_of_nonneg h0, sub_self, zero_div, add_zero]
        refine mem_smoothedSet_grid (.inr ⟨i, by ring⟩) (.inr ⟨0, ?_⟩)
        rw [Int.cast_zero, zero_mul, sub_zero, abs_mul, habs hie, one_mul,
          show (r + r) / 2 = r by ring]
        exact ⟨hs, hr⟩
      · rw [hc, abs_of_nonpos h0, add_neg_cancel, zero_div, mul_zero]
        refine mem_smoothedSet_grid (.inl ⟨0, by simp⟩) (.inl ⟨i, ?_⟩)
        rw [show (i : ℝ) * (2 * π + (r - -r) / 2) - i * (2 * π) = i * r by ring, abs_mul, habs hi,
          one_mul]
        exact ⟨hs, hr⟩

/-- A grid point away from the vertices is on one of the two rounded squares. -/
lemma exists_cornerPath_of_grid (he : e = 1 ∨ e = -1) {v : ℝ × ℝ} (hg : IsGridPoint v)
    (hn : ¬IsNearVertex v) :
    ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ ∃ t, PillowRel (cornerPath i (i * e) t) v := by
  have hπ := pi_gt_three
  have hv : v ∈ pillowDomain := IsPillowMap.mem_pillowDomain_of_grid hg
  -- a point of an axis
  obtain ⟨w, hw, hwv⟩ : ∃ w : ℝ × ℝ, (w.2 = 0 ∧ |w.1| ≤ 2 * π ∨ w.1 = 0 ∧ |w.2| ≤ 2 * π) ∧
      PillowRel w v := by
    have norm : ∀ x : ℝ, ∃ x' : ℝ, |x'| ≤ 2 * π ∧ ∃ m : ℤ, x' = x + m * (4 * π) := fun x => by
      refine ⟨toIcoMod (mul_pos four_pos pi_pos) (-(2 * π)) x, ?_,
        -toIcoDiv (mul_pos four_pos pi_pos) (-(2 * π)) x, ?_⟩
      · obtain ⟨a, b⟩ := toIcoMod_mem_Ico (mul_pos four_pos pi_pos) (-(2 * π)) x
        exact abs_le.2 ⟨a, by linarith⟩
      · rw [toIcoMod, zsmul_eq_mul]; push_cast; ring
    rcases hg with ⟨n, hn'⟩ | ⟨n, hn'⟩ <;> obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
    · obtain ⟨x', hx, m, e'⟩ := norm v.1
      exact ⟨(x', 0), .inl ⟨rfl, hx⟩, m, -k, .inl ⟨e', by rw [hn']; push_cast; ring⟩⟩
    · obtain ⟨x', hx, m, e'⟩ := norm (2 * π - v.1)
      exact ⟨(x', 0), .inl ⟨rfl, hx⟩, m, k, .inr ⟨e', by rw [hn']; push_cast; ring⟩⟩
    · obtain ⟨y', hy, m, e'⟩ := norm v.2
      exact ⟨(0, y'), .inr ⟨rfl, hy⟩, -k, m, .inl ⟨by rw [hn']; push_cast; ring, e'⟩⟩
    · obtain ⟨y', hy, m, e'⟩ := norm (2 * π - v.2)
      exact ⟨(0, y'), .inr ⟨rfl, hy⟩, k, m, .inr ⟨by rw [hn']; push_cast; ring, e'⟩⟩
  have hwn : ¬IsNearVertex w := fun h => hn (h.of_rel hwv.symm)
  have off : ∀ c : ℝ, |c| ≤ 2 * π → (∀ m : ℤ, 1 / 4 ≤ |c - m * (2 * π)|) →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ c', c = s * c' ∧ c' ∈ Icc (1 / 4) (2 * π - 1 / 4) := by
    intro c hc h
    obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
    have h₀ := h 0
    rcases le_total 0 c with h0 | h0
    · have h₁ := h 1
      simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_one, one_mul] at h₀ h₁
      rw [abs_of_nonneg h0] at h₀
      rw [abs_of_nonpos (by linarith)] at h₁
      exact ⟨1, .inl rfl, c, by simp, h₀, by linarith⟩
    · have h₁ := h (-1)
      simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul] at h₀ h₁
      rw [abs_of_nonpos h0] at h₀
      rw [abs_of_nonneg (by linarith)] at h₁
      exact ⟨-1, .inr rfl, -c, by simp, h₀, by linarith⟩
  rcases hw with ⟨h0, hc⟩ | ⟨h0, hc⟩
  · obtain ⟨i, hi, c, hce, hc₁, hc₂⟩ := off w.1 hc fun m => le_of_not_gt fun h =>
      hwn ⟨m, 0, h, by simp [h0]⟩
    refine ⟨i, hi, ?_⟩
    rcases le_or_gt c π with h | h
    · refine ⟨c / (4 * π), ?_⟩
      rw [(cornerPath_div (by rw [abs_of_nonneg (by linarith)]; exact h)).1,
        cornerDist_eq_abs (by rw [abs_of_nonneg (by linarith)]; linarith),
        abs_of_nonneg (by linarith)]
      exact .trans ⟨0, 0, .inl ⟨by rw [hce]; push_cast; ring, by rw [h0]; push_cast; ring⟩⟩ hwv
    · refine ⟨(c - 2 * π + 2 * π) / (4 * π), ?_⟩
      rw [(cornerPath_div (by rw [abs_of_nonpos (by linarith)]; linarith)).2,
        cornerDist_eq_abs (by rw [abs_of_nonpos (by linarith)]; linarith),
        abs_of_nonpos (by linarith)]
      exact .trans ⟨0, 0, .inl ⟨by rw [hce]; push_cast; ring, by rw [h0]; push_cast; ring⟩⟩ hwv
  · obtain ⟨j, hj, c, hce, hc₁, hc₂⟩ := off w.2 hc fun m => le_of_not_gt fun h =>
      hwn ⟨0, m, by simp [h0], h⟩
    have hje : j * e = 1 ∨ j * e = -1 := by
      rcases hj with rfl | rfl <;> rcases he with rfl | rfl <;> simp
    have hee : j * e * e = j := by rcases he with rfl | rfl <;> simp
    refine ⟨j * e, hje, ?_⟩
    rw [hee]
    rcases le_or_gt c π with h | h
    · refine ⟨-c / (4 * π), ?_⟩
      rw [(cornerPath_div (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact h)).1,
        cornerDist_eq_abs (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith), abs_neg,
        abs_of_nonneg (by linarith)]
      exact .trans ⟨0, 0, .inl ⟨by rw [h0]; push_cast; ring, by rw [hce]; push_cast; ring⟩⟩ hwv
    · refine ⟨(2 * π - c + 2 * π) / (4 * π), ?_⟩
      rw [(cornerPath_div (by rw [abs_of_nonneg (by linarith)]; linarith)).2,
        cornerDist_eq_abs (by rw [abs_of_nonneg (by linarith)]; linarith),
        abs_of_nonneg (by linarith)]
      obtain ⟨a, ha⟩ : Odd j := by rcases hj with rfl | rfl <;> decide
      obtain ⟨b, hb⟩ : Odd (j * e) := by rcases hje with h' | h' <;> rw [h'] <;> decide
      refine .trans ⟨b, a, .inr ⟨?_, ?_⟩⟩ hwv
      · simp only [h0, hb]; push_cast; ring
      · simp only [hce, ha]; push_cast; ring

/-- A point of a mixed smoothing is on one of the two rounded squares. -/
lemma exists_cornerPath_of_mem_smoothedSet (he : e = 1 ∨ e = -1) {v : ℝ × ℝ}
    (hv : v ∈ smoothedSet (slopeModel (-(e : ℝ))) (slopeModel (e : ℝ))) :
    ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ ∃ t, PillowRel (cornerPath i (i * e) t) v := by
  have hee := sign_cast he
  have hπ := pi_gt_three
  have window : ∀ {l : ℤ}, l = 1 ∨ l = -1 → ∀ {x y : ℝ}, |x| < 1 → |y| < 1 →
      x * (l * y) = bend ((x - l * y) ^ 2) → ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ ∃ r, |r| ≤ π ∧
        x * modelScale = i * ((cornerDist r + r) / 2) ∧
        y * modelScale = ((i * l : ℤ) : ℝ) * ((cornerDist r - r) / 2) := by
    intro l hl x y hx hy h
    have hne : ¬(x = 0 ∧ l * y = 0) := fun ⟨a, b⟩ => by
      rw [a, b] at h
      have := bend_pos (s := ((0 : ℝ) - 0) ^ 2) (by norm_num)
      linarith
    obtain ⟨s, hs, h₁, h₂⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 ≤ (s : ℝ) * x ∧
        0 ≤ (s : ℝ) * (l * y) := by
      have h0 : 0 ≤ x * (l * y) := h ▸ bend_nonneg _
      rcases lt_trichotomy x 0 with hx' | rfl | hx'
      · exact ⟨-1, .inr rfl, by simpa using hx'.le,
          by simpa using nonpos_of_mul_nonneg_right h0 hx'⟩
      · rcases le_total 0 ((l : ℝ) * y) with h' | h'
        · exact ⟨1, .inl rfl, by simp, by simpa using h'⟩
        · exact ⟨-1, .inr rfl, by simp, by simpa using h'⟩
      · exact ⟨1, .inl rfl, by simpa using hx'.le,
          by simpa using nonneg_of_mul_nonneg_right h0 hx'⟩
    have hc := cornerDist_window h₁ h₂ (by
      rw [← mul_sub, mul_pow, show (s : ℝ) ^ 2 = 1 by rw [sq]; exact sign_cast hs, one_mul]
      linear_combination (x * (l * y)) * sign_cast hs + h)
    refine ⟨s, hs, s * x * modelScale - s * (l * y) * modelScale, ?_, ?_, ?_⟩
    · rw [abs_lt] at hx hy
      rw [modelScale, abs_le]
      rcases hs with rfl | rfl <;> rcases hl with rfl | rfl <;> push_cast <;> constructor <;>
        linarith
    · rw [hc]
      linear_combination -(x * modelScale) * sign_cast hs
    · rw [hc]
      push_cast
      linear_combination -(y * modelScale * (l * l)) * sign_cast hs -
        (y * modelScale) * sign_cast hl
  rcases hv with ⟨hg, hn⟩ | ⟨k, rfl | rfl, p, ⟨hp, hpb⟩, rfl⟩
  · exact exists_cornerPath_of_grid he hg hn
  · simp only [if_pos] at hp
    obtain ⟨i, hi, r, hr, h₁, h₂⟩ := window he (hpb 0) (hpb 1) (by
      have h := hp.1
      rw [show (p 0 + -(e : ℝ) * p 1) ^ 2 = (p 0 - e * p 1) ^ 2 by ring] at h
      linear_combination -h)
    refine ⟨i, hi, r / (4 * π), ?_⟩
    rw [(cornerPath_div hr).1]
    exact ⟨0, 0, .inl ⟨by simp [h₁], by simp [h₂]⟩⟩
  · rw [if_neg (by norm_num)] at hp
    obtain ⟨s, hs, r, hr, h₁, h₂⟩ := window (l := -e) (by rcases he with rfl | rfl <;> simp)
      (hpb 0) (hpb 1) (by
      have h := hp.1
      push_cast
      rw [show (p 0 - -(e : ℝ) * p 1) ^ 2 = (p 0 + e * p 1) ^ 2 by ring]
      linear_combination -h)
    refine ⟨-s, by rcases hs with rfl | rfl <;> simp, (-r + 2 * π) / (4 * π), ?_⟩
    rw [(cornerPath_div (by rwa [abs_neg])).2]
    obtain ⟨q, hq⟩ : Odd (-s) := by rcases hs with rfl | rfl <;> decide
    have hq' : -(s : ℝ) = 2 * q + 1 := by exact_mod_cast hq
    have hc : cornerDist (-r) = cornerDist r := cornerDist_neg r
    refine ⟨q, 0, .inl ⟨?_, ?_⟩⟩
    · push_cast at h₁ ⊢
      rw [hc, h₁]
      linear_combination (2 * π) * hq'
    · push_cast at h₂ ⊢
      rw [hc, h₂]
      ring

/-- The two rounded squares of a mixed smoothing are disjoint. -/
lemma not_pillowRel_cornerPath (he : e = 1 ∨ e = -1) (s t : ℝ) :
    ¬PillowRel (cornerPath 1 e s) (cornerPath (-1) (-e) t) := by
  rintro ⟨m, n, h⟩
  obtain ⟨hx, hy, -, hv⟩ := square_bounds (4 * π * s)
  obtain ⟨hx', hy', -, -⟩ := square_bounds (4 * π * t)
  have sum : ∀ {k : ℤ} {x y : ℝ}, x ∈ Icc 0 (2 * π) → y ∈ Icc 0 (2 * π) →
      x + y = k * (4 * π) → x = 0 ∨ x = 2 * π := by
    intro k x y hx hy h
    have h₀ : (0 : ℤ) ≤ k := by
      have : (0 : ℝ) ≤ (k : ℤ) := by nlinarith [hx.1, hy.1, pi_pos]
      exact_mod_cast this
    have h₁ : k ≤ 1 := by
      have : ((k : ℤ) : ℝ) ≤ 1 := by nlinarith [hx.2, hy.2, pi_pos]
      exact_mod_cast this
    interval_cases k
    · left; push_cast at h; linarith [hx.1, hy.1]
    · right; push_cast at h; linarith [hx.2, hy.2]
  have diff : ∀ {k : ℤ} {x y : ℝ}, x ∈ Icc 0 (2 * π) → y ∈ Icc 0 (2 * π) →
      x - y = (2 * k + 1) * (2 * π) → x = 0 ∨ x = 2 * π := by
    intro k x y hx hy h
    have h₀ : (-1 : ℤ) ≤ 2 * k + 1 := by
      have : (-1 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) := by push_cast; nlinarith [hx.1, hy.2, pi_pos]
      exact_mod_cast this
    have h₁ : 2 * k + 1 ≤ 1 := by
      have : ((2 * k + 1 : ℤ) : ℝ) ≤ 1 := by push_cast; nlinarith [hx.2, hy.1, pi_pos]
      exact_mod_cast this
    obtain rfl | rfl : k = -1 ∨ k = 0 := by omega
    · left; push_cast at h; linarith [hx.1, hy.2]
    · right; push_cast at h; linarith [hx.2, hy.1]
  refine hv ?_
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [cornerPath] at h₁ h₂ <;> push_cast at h₁ h₂
  · refine ⟨sum hx hx' (k := m) (by linarith), ?_⟩
    rcases he with rfl | rfl <;> push_cast at h₂
    · exact sum hy hy' (k := n) (by linarith)
    · exact sum hy hy' (k := -n) (by push_cast; linarith)
  · refine ⟨diff hx hx' (k := m) (by linarith), ?_⟩
    rcases he with rfl | rfl <;> push_cast at h₂
    · exact diff hy hy' (k := n) (by linarith)
    · exact diff hy hy' (k := -n - 1) (by push_cast; linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {P : ℝ × ℝ → F}
  {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

namespace IsPillowMap

/-- The loop around the removed point `(iπ, jπ)`. -/
abbrev cornerCurve (hP : IsPillowMap o P) (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) :
    SimpleClosedCurve I F :=
  hP.curve (isPillowPath_cornerPath hi hj)

/-- A quarter turn about `(π, π)` exchanges the loops around the removed points. -/
theorem range_cornerCurve_turn (hP : IsPillowMap o P) (h : (0 : ℤ) * 0 - (-1) * 1 = 1)
    (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) :
    ((hP.comp_affine h).cornerCurve hi hj).range = (hP.cornerCurve hj hi).range := by
  refine hP.range_curve_eq h (isPillowPath_cornerPath hi hj) (isPillowPath_cornerPath hj hi)
    (σ := fun t => t - 1 / 2) (fun y => ⟨y + 1 / 2, by ring⟩) fun t => ?_
  obtain ⟨a, rfl⟩ : Odd j := by rcases hj with rfl | rfl <;> decide
  have hX : squareX (4 * π * t) = 2 * π - squareY (4 * π * (t - 1 / 2)) := by
    rw [show 4 * π * t = 4 * π * (t - 1 / 2) + 2 * π by ring]
    simp only [squareX, squareY, squarePoint,
      show 4 * π * (t - 1 / 2) + 2 * π + 2 * π = 4 * π * (t - 1 / 2) + 4 * π by ring,
      squareWave_add_four_pi]
    ring
  have hY : squareY (4 * π * t) = squareX (4 * π * (t - 1 / 2)) := by
    rw [show 4 * π * t = 4 * π * (t - 1 / 2) + 2 * π by ring]
    simp only [squareX, squareY, squarePoint,
      show 4 * π * (t - 1 / 2) + 2 * π + 2 * π = 4 * π * (t - 1 / 2) + 4 * π by ring,
      squareWave_add_four_pi]
    ring
  refine ⟨-a, 0, .inl ⟨?_, ?_⟩⟩ <;> simp only [pillowAffine, cornerPath, hX, hY] <;> push_cast <;>
    ring

variable [T2Space F]

/-- A mixed smoothing is the product of the loops around two opposite removed points. -/
theorem mk_isSmoothed_mixed (hP : IsPillowMap o P) (R : Type*) [CommRing R] (A : Rˣ)
    (he : e = 1 ∨ e = -1) (he' : -e = 1 ∨ -e = -1)
    (hL : IsSmoothed P (slopeModel (-(e : ℝ))) (slopeModel (e : ℝ)) L) :
    SkeinAlgebra.mk o R A L =
      SkeinAlgebra.mk o R A (hP.cornerCurve (.inl rfl) he).flatLift *
        SkeinAlgebra.mk o R A (hP.cornerCurve (.inr rfl) he').flatLift := by
  set γ := hP.cornerCurve (.inl rfl) he
  set δ := hP.cornerCurve (.inr rfl) he'
  have himg := IsSmoothed.image_eq_image hL slopeModel_height slopeModel_height
  have hmid : ∀ i t, (L.curve i t).2 = toHeight (1 / 2) := fun i t => by
    obtain ⟨v, -, hv⟩ := himg.subset (FramedLink.mem_image.2 ⟨i, t, rfl⟩)
    exact congrArg Prod.snd hv.symm
  have hmem : ∀ {i : ℤ}, (i = 1 ∨ i = -1) → ∀ t, cornerPath i (i * e) t ∈ pillowDomain := by
    intro i hi t
    refine (isPillowPath_cornerPath hi ?_).mem t
    rcases hi with rfl | rfl <;> rcases he with rfl | rfl <;> simp
  have hd : δ.flatLift.shadowPoints = δ.range := by
    show (⋃ _ : Fin 1, range fun t => δ t) = _
    rw [iUnion_const]
    rfl
  refine SkeinAlgebra.mk_eq_mul_of_shadowPoints_eq o R A (L₀ := δ.flatLift)
    hL.framing.isVerticallyFramed
    (fun i j s t h => L.isFramedLinkBand.injective i j s t
      (Prod.ext h ((hmid i s).trans (hmid j t).symm)))
    (fun _ _ => ⟨1, one_pos, rfl⟩)
    (fun i j s t h => ⟨Subsingleton.elim (α := Fin 1) i j, δ.injective_mod s t h⟩) γ ?_ ?_
  · rw [hd, Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact not_pillowRel_cornerPath he s t ((hP.eq_iff _
      ((isPillowPath_cornerPath (.inl rfl) he).mem s) _
      ((isPillowPath_cornerPath (.inr rfl) he').mem t)).1 ht.symm)
  · rw [hd, show L.shadowPoints = Prod.fst '' L.image by
      rw [FramedLink.shadowPoints_eq_image, FramedLink.image, image_image], himg, image_image,
      range_curve, range_curve]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨i, hi, t, ht⟩ := exists_cornerPath_of_mem_smoothedSet he hv
      have := hP.eq_of_rel (hmem hi t) (smoothedSet_subset_pillowDomain hv) ht
      rcases hi with rfl | rfl
      · exact .inl ⟨t, by simpa using this⟩
      · exact .inr ⟨t, by simpa using this⟩
    all_goals rintro _ ⟨t, rfl⟩
    · obtain ⟨v, hv, h⟩ := cornerPath_subset_smoothedSet (i := 1) (.inl rfl) he t
      exact ⟨v, hv, by simpa using
        (hP.eq_of_rel (hmem (.inl rfl) t) (smoothedSet_subset_pillowDomain hv) h).symm⟩
    · obtain ⟨v, hv, h⟩ := cornerPath_subset_smoothedSet (i := -1) (.inr rfl) he t
      exact ⟨v, hv, by simpa using
        (hP.eq_of_rel (hmem (.inr rfl) t) (smoothedSet_subset_pillowDomain hv) h).symm⟩

/-- The product of the axes in terms of the two lines of slope `±1` and the loops around the four
removed points. -/
theorem axisCurve_mul_crossCurve_eq (hP : IsPillowMap o P) (hE : finrank ℝ E = 2) (R : Type*)
    [CommRing R] (A : Rˣ) :
    SkeinAlgebra.mk o R A hP.axisCurve.flatLift * SkeinAlgebra.mk o R A hP.crossCurve.flatLift =
      ((A : R) * A) • SkeinAlgebra.mk o R A (hP.curve isPillowPath_risingLine).flatLift +
        ((↑A⁻¹ : R) * ↑A⁻¹) •
          SkeinAlgebra.mk o R A (hP.curve isPillowPath_fallingLine).flatLift +
        (SkeinAlgebra.mk o R A (hP.cornerCurve (.inl rfl) (.inr rfl)).flatLift *
            SkeinAlgebra.mk o R A (hP.cornerCurve (.inr rfl) (.inl rfl)).flatLift +
          SkeinAlgebra.mk o R A (hP.cornerCurve (.inl rfl) (.inl rfl)).flatLift *
            SkeinAlgebra.mk o R A (hP.cornerCurve (.inr rfl) (.inr rfl)).flatLift) := by
  obtain ⟨LAA, LAB, LBA, LBB, h, hAA, hAB, hBA, hBB⟩ := hP.exists_smoothings hE R A
  rw [h, hP.mk_isSmoothed_AA R A hAA, hP.mk_isSmoothed_BB R A hBB,
    hP.mk_isSmoothed_mixed R A (L := LAB) (e := -1) (.inr rfl) (.inl rfl)
      (by rwa [show (-((-1 : ℤ) : ℝ)) = 1 by norm_num, show ((-1 : ℤ) : ℝ) = -1 by norm_num,
        slopeModel_one, slopeModel_neg_one]),
    hP.mk_isSmoothed_mixed R A (L := LBA) (e := 1) (.inl rfl) (.inr rfl)
      (by rwa [Int.cast_one, slopeModel_one, slopeModel_neg_one])]

end IsPillowMap

end Canon.QuantumCommutation
