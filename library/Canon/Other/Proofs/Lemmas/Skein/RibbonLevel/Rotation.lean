import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Cluster
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.HalfTurn
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LevelPath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The word of a turning cluster

Points on the `x`-axis round a centre, framed as in a drawing and turned once round the centre,
have the word of the full turn of their bundle, the positive one for a clockwise turn.

## Main definitions

* `Canon.Skein.RibbonLevel.rotate`, `Canon.Skein.RibbonLevel.turned`: turned vectors and levels.

## Main results

* `Canon.Skein.RibbonLevel.wordIsotopic_levelWord_turned`: a turning cluster gives a full turn.
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

section Words

variable {ι : Type w} (e : ι → TangleEnd κ) (over : ι → ι → Bool)

/-- A strand pulled across strands that are all on one side of it is one braiding. -/
theorem pullWord_eq_braidWord {o : Bool} {a : ι} :
    ∀ {A : List ι}, (∀ x ∈ A, over x a = o) →
      pullWord (Coupon := Coupon) e over a A = braidWord o (A.map e) [e a]
  | [], _ => rfl
  | x :: A, h => by
    simp [pullWord, braidWord, passRight, Slice.whisker, h x List.mem_cons_self,
      pullWord_eq_braidWord fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- An order reversed in layers is a half turn. -/
theorem layeredWord_reverse [DecidableEq ι] {o : Bool} {l : List ι} (hd : l.Nodup)
    (h : l.Pairwise fun x a => over x a = o) :
    layeredWord (Coupon := Coupon) e over l l.reverse = halfTurnWord o (l.reverse.map e) := by
  induction l using List.reverseRecOn with
  | nil => simp [halfTurnWord]
  | append_singleton l z ih =>
    obtain ⟨hl, -, hz⟩ := List.pairwise_append.1 h
    obtain ⟨hdl, -, hdz⟩ := List.nodup_append.1 hd
    have hnot : z ∉ l := fun hm => hdz z hm z List.mem_cons_self rfl
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      layeredWord_split e over hnot, List.append_nil, ih hdl hl,
      pullWord_eq_braidWord e over fun x hx => hz x hx z List.mem_cons_self]
    simp [halfTurnWord, ← List.map_reverse]

/-- One curl of one sign on each strand, as a word of curls. -/
theorem curlsWord_const (o : Bool) (l : List ι) :
    curlsWord (Coupon := Coupon) e (fun _ => bif o then 1 else -1) l =
      curlsEachWord o (l.map e) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases o <;> simp_all [curlsWord, curlsEachWord, curlPower]

end Words

/-- A vector of the plane turned clockwise by an angle, in the coordinates `x` and `z`. -/
def rotate (φ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * cos φ + p.2 * sin φ, p.2 * cos φ - p.1 * sin φ)

@[simp]
theorem rotate_zero (p : ℝ × ℝ) : rotate 0 p = p := by simp [rotate]

/-- Points given by offsets from a centre and framings, turned clockwise round the centre. -/
def turned {ι : Type w} (φ : ℝ) (c : ℝ × ℝ) (b : Level ι) : Level ι :=
  fun j => (c + rotate φ (b j).1, rotate φ (b j).2)

variable {n : ℕ} (e : Fin n → TangleEnd κ) {b : Level (Fin n)}

/-- Points on the axis in their order, turned, are still a level. -/
theorem isLevel_turned (hax : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (e j))
    (hmono : StrictMono fun j => (b j).1.1) (φ : ℝ) (c : ℝ × ℝ) : IsLevel (turned φ c b) := by
  constructor
  · intro i j hij
    simp only [turned, rotate, (hax i).1, (hax j).1, add_right_inj, Prod.mk.injEq] at hij
    refine hmono.injective ?_
    have h := sin_sq_add_cos_sq φ
    show (b i).1.1 = (b j).1.1
    linear_combination cos φ * hij.1 - sin φ * hij.2 - ((b i).1.1 - (b j).1.1) * h
  · intro i h
    have h' := sin_sq_add_cos_sq φ
    simp only [turned, rotate, (hax i).2, drawnFrame, Prod.mk_eq_zero] at h
    split_ifs at h <;> nlinarith [h.1, h.2]

/-- Turned points stay in their order while the axis points to the right. -/
theorem listing_turned (hax : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (e j))
    (hmono : StrictMono fun j => (b j).1.1) {φ : ℝ} (h : 0 < cos φ ∨ cos φ = 0 ∧ sin φ < 0)
    (c : ℝ × ℝ) : listing (turned φ c b) = List.finRange n := by
  refine listing_eq _ (isLevel_turned e hax hmono φ c) (List.nodup_finRange n) List.mem_finRange ?_
  refine (List.pairwise_lt_finRange n).imp fun {i j} hij => ?_
  have := hmono hij
  simp only [leftOf, decide_eq_true_eq, turned, rotate, (hax i).1, (hax j).1, Prod.fst_add,
    Prod.snd_add, zero_mul, add_zero, zero_sub]
  rcases h with h | ⟨h, hs⟩
  · exact .inl (by nlinarith)
  · exact .inr ⟨by simp [h], by nlinarith⟩

/-- Turned points are in the opposite order while the axis points to the left. -/
theorem listing_turned_reverse (hax : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (e j))
    (hmono : StrictMono fun j => (b j).1.1) {φ : ℝ} (h : cos φ < 0 ∨ cos φ = 0 ∧ 0 < sin φ)
    (c : ℝ × ℝ) : listing (turned φ c b) = (List.finRange n).reverse := by
  refine listing_eq _ (isLevel_turned e hax hmono φ c)
    (List.nodup_reverse.2 (List.nodup_finRange n))
    (fun i => List.mem_reverse.2 (List.mem_finRange i)) ?_
  refine List.pairwise_reverse.2 ((List.pairwise_lt_finRange n).imp fun {i j} hij => ?_)
  have := hmono hij
  simp only [leftOf, decide_eq_true_eq, turned, rotate, (hax i).1, (hax j).1, Prod.fst_add,
    Prod.snd_add, zero_mul, add_zero, zero_sub]
  rcases h with h | ⟨h, hs⟩
  · exact .inl (by nlinarith)
  · exact .inr ⟨by simp [h], by nlinarith⟩

/-- The angle of a turned framing of a drawing. -/
theorem frameArg_rotate (a : TangleEnd κ) {φ θ : ℝ} (hθ : θ ∈ Ioc (-π) π)
    (hc : cos θ = cos φ) (hs : sin θ = -sin φ) :
    frameArg a (rotate φ (drawnFrame a)) = θ := by
  have h : frameArg a (rotate φ (drawnFrame a)) = Complex.arg ⟨cos θ, sin θ⟩ := by
    cases ha : a.2 <;> simp [frameArg, rotate, drawnFrame, ha, hc, hs]
  rw [h, show (⟨cos θ, sin θ⟩ : ℂ) = Complex.cos θ + Complex.sin θ * Complex.I by
    apply Complex.ext <;>
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im]]
  exact Complex.arg_cos_add_sin_mul_I hθ

/-- The quarters of a turn cut into `4 * M` equal parts. -/
theorem quarter_signs {M k : ℕ} (hM : 0 < M) (hk : k ≤ 4 * M) :
    (k < M ∨ 3 * M < k → 0 < cos (π * k / (2 * M))) ∧
      (M < k ∧ k < 3 * M → cos (π * k / (2 * M)) < 0) ∧
      (k = M → cos (π * k / (2 * M)) = 0 ∧ sin (π * k / (2 * M)) = 1) ∧
      (k = 3 * M → cos (π * k / (2 * M)) = 0 ∧ sin (π * k / (2 * M)) = -1) := by
  have hπ := pi_pos
  have hM' : (0 : ℝ) < 2 * M := by positivity
  have hk' : (k : ℝ) ≤ 4 * M := by exact_mod_cast hk
  refine ⟨?_, fun ⟨h, h'⟩ => ?_, fun h => ?_, fun h => ?_⟩
  · rintro (h | h)
    · have h' : (k : ℝ) < M := by exact_mod_cast h
      refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (neg_lt_zero.2 (half_pos hπ)) (by positivity)
      rw [div_lt_iff₀ hM']
      nlinarith
    · have h' : (3 * M : ℝ) < k := by exact_mod_cast h
      rw [← cos_sub_two_pi]
      refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hM']
        nlinarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hM']
        nlinarith
  · have h₁ : (M : ℝ) < k := by exact_mod_cast h
    have h₂ : (k : ℝ) < 3 * M := by exact_mod_cast h'
    refine cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
    · rw [lt_div_iff₀ hM']
      nlinarith
    · rw [div_lt_iff₀ hM']
      nlinarith
  · rw [h, show π * (M : ℝ) / (2 * M) = π / 2 by field_simp]
    exact ⟨cos_pi_div_two, sin_pi_div_two⟩
  · rw [h, show π * ((3 * M : ℕ) : ℝ) / (2 * M) = π / 2 + π by push_cast; field_simp; ring,
      cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two]
    simp

/-- The angle at step `k` of a turn in `4 * M` steps, clockwise when `o` holds. -/
private def stepAngle (o : Bool) (M k : ℕ) : ℝ :=
  bif o then π * k / (2 * M) else -(π * k / (2 * M))

/-- The delay of the passages in an anticlockwise turn. -/
private def delay (o : Bool) : ℕ := bif o then 0 else 1

/-- The framing angles at the steps of a turn. -/
private theorem frameArg_step (a : TangleEnd κ) (o : Bool) {M k : ℕ} (hM : 0 < M)
    (hk : k ≤ 4 * M) :
    frameArg a (rotate (stepAngle o M k) (drawnFrame a)) =
      2 * π * ((bif o then 1 else -1) *
        ((if 2 * M + delay o ≤ k then 1 else 0) - (k : ℝ) / (4 * M))) := by
  have hπ := pi_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hk' : (k : ℝ) ≤ 4 * M := by exact_mod_cast hk
  have hr : π * (k : ℝ) / (2 * M) = 2 * π * ((k : ℝ) / (4 * M)) := by field_simp; ring
  set r := (k : ℝ) / (4 * M)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).2 hk'
  have hlt : ∀ {m : ℕ}, k < m → r < m / (4 * M) := fun h =>
    div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)
  have hle : ∀ {m : ℕ}, m ≤ k → (m : ℝ) / (4 * M) ≤ r := fun h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hhalf : ((2 * M : ℕ) : ℝ) / (4 * M) = 1 / 2 := by push_cast; field_simp; ring
  cases o with
  | true =>
    split_ifs with h <;> simp only [stepAngle, delay, cond_true, add_zero, hr, one_mul] at h ⊢
    · have := hle h
      rw [hhalf] at this
      refine frameArg_rotate a ⟨by nlinarith, by nlinarith⟩ ?_ ?_
      · rw [show 2 * π * (1 - r) = 2 * π - 2 * π * r by ring, cos_two_pi_sub]
      · rw [show 2 * π * (1 - r) = 2 * π - 2 * π * r by ring, sin_two_pi_sub]
    · have := hlt (not_le.1 h)
      rw [hhalf] at this
      refine frameArg_rotate a ⟨by nlinarith, by nlinarith⟩ ?_ ?_ <;> simp
  | false =>
    split_ifs with h <;> simp only [stepAngle, delay, cond_false, hr] at h ⊢
    · have h' : ((2 * M : ℕ) : ℝ) / (4 * M) < r :=
        div_lt_div_of_pos_right (by exact_mod_cast (show 2 * M < k by omega)) (by positivity)
      rw [hhalf] at h'
      refine frameArg_rotate a ⟨by nlinarith, by nlinarith⟩ ?_ ?_
      · rw [show 2 * π * (-1 * (1 - r)) = 2 * π * r - 2 * π by ring, cos_sub_two_pi, cos_neg]
      · rw [show 2 * π * (-1 * (1 - r)) = 2 * π * r - 2 * π by ring, sin_sub_two_pi, sin_neg,
          neg_neg]
    · have h' := hle (show k ≤ k from le_rfl)
      have : r ≤ 1 / 2 := hhalf ▸
        div_le_div_of_nonneg_right (by exact_mod_cast (show k ≤ 2 * M by omega)) (by positivity)
      refine frameArg_rotate a ⟨by nlinarith, by nlinarith⟩ ?_ ?_ <;> simp

/-- The order at the steps of a turn. -/
private theorem listing_step (hax : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (e j))
    (hmono : StrictMono fun j => (b j).1.1) (o : Bool) {M k : ℕ} (hM : 0 < M) (hk : k ≤ 4 * M)
    (c : ℝ × ℝ) : listing (turned (stepAngle o M k) c b) =
      if M + delay o ≤ k ∧ k < 3 * M + delay o then (List.finRange n).reverse
      else List.finRange n := by
  obtain ⟨hp, hn, hq, hq'⟩ := quarter_signs hM hk
  rcases lt_trichotomy k M with h | rfl | h
  · rw [if_neg (by omega)]
    refine listing_turned e hax hmono (.inl ?_) c
    cases o <;> simpa [stepAngle] using hp (.inl h)
  · obtain ⟨hc, hs⟩ := hq rfl
    cases o with
    | true =>
      rw [if_pos (by simp only [delay, cond_true]; omega)]
      exact listing_turned_reverse e hax hmono (.inr ⟨hc, by simp [hs]⟩) c
    | false =>
      rw [if_neg (by simp only [delay, cond_false]; omega)]
      refine listing_turned e hax hmono (.inr ⟨?_, ?_⟩) c <;> simp [hc, hs, stepAngle]
  rcases lt_trichotomy k (3 * M) with h' | h' | h'
  · have hd : delay o ≤ 1 := by cases o <;> simp [delay]
    rw [if_pos (by omega)]
    refine listing_turned_reverse e hax hmono (.inl ?_) c
    cases o <;> simpa [stepAngle] using hn ⟨h, h'⟩
  · obtain ⟨hc, hs⟩ := hq' h'
    cases o with
    | true =>
      rw [if_neg (by simp only [delay, cond_true]; omega)]
      exact listing_turned e hax hmono (.inr ⟨hc, by simp [hs]⟩) c
    | false =>
      rw [if_pos (by simp only [delay, cond_false]; omega)]
      refine listing_turned_reverse e hax hmono (.inr ⟨?_, ?_⟩) c <;> simp [hc, hs, stepAngle]
  · have hd : delay o ≤ 1 := by cases o <;> simp [delay]
    rw [if_neg (by omega)]
    refine listing_turned e hax hmono (.inl ?_) c
    cases o <;> simpa [stepAngle] using hp (.inr h')

/-- Two rotations of a vector on the axis differ by no more than the angle between them. -/
theorem norm_rotate_sub_le (φ ψ : ℝ) (p : ℝ × ℝ) (hp : p.2 = 0) :
    ‖rotate φ p - rotate ψ p‖ ≤ |p.1| * |φ - ψ| := by
  have hc := abs_cos_sub_cos_le φ ψ
  have hs : |sin ψ - sin φ| ≤ |φ - ψ| := by
    rw [abs_sub_comm φ ψ]
    exact abs_sin_sub_sin_le ψ φ
  simp only [rotate, hp, zero_mul, add_zero, zero_sub, Prod.norm_def, Prod.mk_sub_mk,
    Real.norm_eq_abs, neg_sub_neg, ← mul_sub, abs_mul]
  exact max_le (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

/-- A rotated vector on the axis keeps at least half its length in one coordinate. -/
theorem le_norm_rotate (φ : ℝ) (p : ℝ × ℝ) (hp : p.2 = 0) : |p.1| / 2 ≤ ‖rotate φ p‖ := by
  simp only [rotate, hp, zero_mul, add_zero, zero_sub, Prod.norm_def, Real.norm_eq_abs, abs_neg,
    abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg p.1)]
  refine (div_eq_mul_inv _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  by_contra! h
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 h
  nlinarith [sin_sq_add_cos_sq φ, sq_abs (cos φ), sq_abs (sin φ), abs_nonneg (cos φ),
    abs_nonneg (sin φ)]

variable {w : List (Slice κ Coupon)}

/-- A turn may be cut into equal parts that are short against all distances. -/
private theorem isLevelWord_chainWord_turned (o : Bool)
    (hax : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (e j))
    (hmono : StrictMono fun j => (b j).1.1) (c : ℝ × ℝ) {δ : ℝ} (hδ1 : δ < 1 / 10)
    (hδb : ∀ i j, i ≠ j → |(b i).1.1| * δ < |(b i).1.1 - (b j).1.1| / 8) {M : ℕ} (hM : 0 < M)
    (hstep : π / (2 * M) < δ) :
    IsLevelWord (Coupon := Coupon) e
      (fun u => turned (bif o then 2 * π * u else -(2 * π * u)) c b) 0 1
      (chainWord e (fun u => turned (bif o then 2 * π * u else -(2 * π * u)) c b)
        (fun k => (k : ℝ) / (4 * M)) (4 * M)) := by
  have hπ := pi_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set t : ℕ → ℝ := fun k => (k : ℝ) / (4 * M)
  set γ : ℝ → Level (Fin n) := fun u => turned (bif o then 2 * π * u else -(2 * π * u)) c b
  refine ⟨4 * M, t, by simp [t], by simp only [t]; push_cast; field_simp, fun k hk => ?_, rfl⟩
  have hle : t k ≤ t (k + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast k.le_succ) (by positivity)
  refine ⟨hle, γ (t k), isLevel_turned e hax hmono _ _, fun s hs i => ?_⟩
  set φ : ℝ := bif o then 2 * π * t k else -(2 * π * t k)
  set ψ : ℝ := bif o then 2 * π * s else -(2 * π * s)
  have hd : |ψ - φ| ≤ δ := by
    have : |ψ - φ| = 2 * π * (s - t k) := by
      have h0 : 0 ≤ 2 * π * (s - t k) := mul_nonneg (by positivity) (sub_nonneg.2 hs.1)
      cases o <;> simp only [φ, ψ, cond_true, cond_false]
      · rw [show -(2 * π * s) - -(2 * π * t k) = -(2 * π * (s - t k)) by ring, abs_neg,
          abs_of_nonneg h0]
      · rw [← mul_sub, abs_of_nonneg h0]
    rw [this]
    refine le_trans ?_ hstep.le
    have h1 : t (k + 1) = t k + 1 / (4 * M) := by simp only [t]; push_cast; ring
    calc 2 * π * (s - t k) ≤ 2 * π * (1 / (4 * M)) :=
          mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
      _ = π / (2 * M) := by field_simp; ring
  refine ⟨?_, fun j hj => ?_⟩
  · have hf0 : (drawnFrame (e i)).2 = 0 := rfl
    have hf1 : |(drawnFrame (e i)).1| = 1 := by unfold drawnFrame; split_ifs <;> simp
    simp only [γ, turned, (hax i).2]
    have h₁ := norm_rotate_sub_le ψ φ _ hf0
    have h₂ := le_norm_rotate φ _ hf0
    rw [hf1] at h₁ h₂
    linarith
  · simp only [γ, turned, add_sub_add_left_eq_sub]
    have h₁ := norm_rotate_sub_le ψ φ _ (hax i).1
    have h₂ := le_norm_rotate φ ((b i).1 - (b j).1) (by simp [(hax i).1, (hax j).1])
    have hlin : rotate φ (b i).1 - rotate φ (b j).1 = rotate φ ((b i).1 - (b j).1) := by
      ext <;> simp [rotate] <;> ring
    rw [hlin]
    simp only [Prod.fst_sub] at h₂
    have h₃ := hδb i j hj.symm
    have h₄ : |(b i).1.1| * |ψ - φ| ≤ |(b i).1.1| * δ :=
      mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    linarith

/-- The word of one step of a turn: a half turn at the quarters, curls at the half. -/
private theorem stepWord_turn (o : Bool)
    (hax : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (e j))
    (hmono : StrictMono fun j => (b j).1.1) (c : ℝ × ℝ) {M k : ℕ} (hM1 : 1 < M)
    (hk : k < 4 * M) :
    stepWord (Coupon := Coupon) e (turned (stepAngle o M k) c b)
        (turned (stepAngle o M (k + 1)) c b) =
      (if k + 1 = M + delay o then halfTurnWord o ((List.finRange n).map e).reverse else []) ++
        ((if k + 1 = 2 * M + delay o then curlsEachWord o ((List.finRange n).map e).reverse
          else []) ++
          if k + 1 = 3 * M + delay o then halfTurnWord o ((List.finRange n).map e) else []) := by
  let := Classical.decEq (Fin n)
  have hπ := pi_pos
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hdelay : delay o ≤ 1 := by cases o <;> simp [delay]
  set s := (List.finRange n).map e with hs
  set A := M + delay o with hA
  set B := 2 * M + delay o with hB
  set C := 3 * M + delay o with hC
  have hturn : turns e (turned (stepAngle o M k) c b) (turned (stepAngle o M (k + 1)) c b) =
      fun _ => (if k + 1 = B then (bif o then 1 else -1) else 0 : ℤ) := by
    funext i
    have h0 := frameArg_step (e i) o hM hk.le
    have h1 := frameArg_step (e i) o hM (show k + 1 ≤ 4 * M by omega)
    have hsmall : (1 : ℝ) / (4 * M) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) < M := by exact_mod_cast hM1
      linarith
    have hpos : (0 : ℝ) < 1 / (4 * M) := by positivity
    simp only [turns, turned, (hax i).2, h0, h1, ← mul_sub]
    rw [mul_div_cancel_left₀ _ (by positivity : (2 * π) ≠ 0), round_eq, Int.floor_eq_iff]
    push_cast
    rw [show ((k : ℝ) + 1) / (4 * M) = (k : ℝ) / (4 * M) + 1 / (4 * M) by ring]
    by_cases hk1 : k + 1 = B
    · rw [if_pos (show 2 * M + delay o ≤ k + 1 by omega),
        if_neg (show ¬2 * M + delay o ≤ k by omega), if_pos hk1]
      cases o <;> simp only [cond_true, cond_false] <;> push_cast <;> constructor <;> linarith
    · by_cases hk2 : B ≤ k
      · rw [if_pos (show 2 * M + delay o ≤ k + 1 by omega),
          if_pos (show 2 * M + delay o ≤ k from hk2), if_neg hk1]
        cases o <;> simp only [cond_true, cond_false] <;> constructor <;> linarith
      · rw [if_neg (show ¬2 * M + delay o ≤ k + 1 by omega),
          if_neg (show ¬2 * M + delay o ≤ k from hk2), if_neg hk1]
        cases o <;> simp only [cond_true, cond_false] <;> constructor <;> linarith
  have hL0 := listing_step e hax hmono o hM hk.le c
  have hL1 := listing_step e hax hmono o hM (show k + 1 ≤ 4 * M by omega) c
  rw [← hA, ← hC] at hL0 hL1
  simp only [stepWord, hturn]
  by_cases hkA : k + 1 = A
  · rw [hL0, hL1, if_pos hkA, if_neg (show ¬k + 1 = B by omega),
      if_neg (show ¬k + 1 = B by omega),
      if_neg (show ¬k + 1 = C by omega), if_neg (show ¬(A ≤ k ∧ k < C) by omega),
      if_pos (show A ≤ k + 1 ∧ k + 1 < C by omega), List.append_nil,
      curlsWord_eq_nil e fun _ _ => rfl, List.append_nil,
      List.append_nil, layeredWord_reverse e _ (o := o) (List.nodup_finRange n), hs,
      List.map_reverse]
    refine (List.pairwise_lt_finRange n).imp fun {i j} hij => ?_
    have hm := hmono hij
    cases o with
    | true =>
      obtain rfl : k = M - 1 := by simp [hA, delay] at hkA; omega
      have hpos : 0 < sin (π * ((M - 1 : ℕ) : ℝ) / (2 * M)) := by
        have h1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - 1 by omega)
        have h2 : ((M - 1 : ℕ) : ℝ) < M := by exact_mod_cast (show M - 1 < M by omega)
        refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      simp only [decide_eq_true_eq, turned, rotate, stepAngle, (hax i).1, (hax j).1,
        cond_true, Prod.snd_add, zero_mul, zero_sub]
      nlinarith
    | false =>
      obtain rfl : k = M := by simp [hA, delay] at hkA; omega
      obtain ⟨-, -, hq, -⟩ := quarter_signs hM hk.le
      simp only [decide_eq_false_iff_not, turned, rotate, stepAngle, (hax i).1, (hax j).1,
        cond_false, Prod.snd_add, zero_mul, zero_sub, sin_neg, (hq rfl).2]
      linarith
  by_cases hkC : k + 1 = C
  · rw [hL0, hL1, if_neg hkA, if_neg (show ¬k + 1 = B by omega),
      if_neg (show ¬k + 1 = B by omega), if_pos hkC, if_pos (by omega), if_neg (by omega),
      curlsWord_eq_nil e fun _ _ => rfl, List.append_nil, List.nil_append, List.nil_append]
    have := layeredWord_reverse (Coupon := Coupon) e
      (fun i j => decide ((turned (stepAngle o M k) c b j).1.2 <
        (turned (stepAngle o M k) c b i).1.2)) (o := o)
      (List.nodup_reverse.2 (List.nodup_finRange n))
      (List.pairwise_reverse.2 ((List.pairwise_lt_finRange n).imp fun {i j} hij => ?_))
    · simpa [hs] using this
    have hm := hmono hij
    cases o with
    | true =>
      obtain rfl : k = 3 * M - 1 := by simp [hC, delay] at hkC; omega
      have hneg : sin (π * ((3 * M - 1 : ℕ) : ℝ) / (2 * M)) < 0 := by
        have h1 : (2 * M : ℝ) < ((3 * M - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * M < 3 * M - 1 by omega)
        have h2 : ((3 * M - 1 : ℕ) : ℝ) < 3 * M := by
          exact_mod_cast (show 3 * M - 1 < 3 * M by omega)
        rw [← sin_sub_two_pi]
        refine sin_neg_of_neg_of_neg_pi_lt ?_ ?_
        · rw [sub_neg, div_lt_iff₀ (by positivity)]
          nlinarith
        · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
          nlinarith
      simp only [decide_eq_true_eq, turned, rotate, stepAngle, (hax i).1, (hax j).1,
        cond_true, Prod.snd_add, zero_mul, zero_sub]
      nlinarith
    | false =>
      obtain rfl : k = 3 * M := by simp [hC, delay] at hkC; omega
      obtain ⟨-, -, -, hq⟩ := quarter_signs hM hk.le
      simp only [decide_eq_false_iff_not, turned, rotate, stepAngle, (hax i).1, (hax j).1,
        cond_false, Prod.snd_add, zero_mul, zero_sub, sin_neg, (hq rfl).2]
      linarith
  · have hLL : listing (turned (stepAngle o M k) c b) =
        listing (turned (stepAngle o M (k + 1)) c b) := by
      rw [hL0, hL1]
      split_ifs <;> first | rfl | omega
    rw [hLL, layeredWord_self, if_neg hkA, if_neg hkC, List.nil_append, List.nil_append,
      List.append_nil, hL1]
    split_ifs with h₁ h₂ <;> first | omega | skip
    · simpa [hs] using curlsWord_const (Coupon := Coupon) e o (List.finRange n).reverse
    all_goals exact curlsWord_eq_nil e fun _ _ => rfl

/-- A cluster on the axis turned once round its centre has the word of the full turn of its
bundle, positive for a clockwise turn. -/
theorem wordIsotopic_levelWord_turned (o : Bool)
    (hax : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (e j))
    (hmono : StrictMono fun j => (b j).1.1) (c : ℝ × ℝ)
    (h : IsLevelWord e (fun u => turned (bif o then 2 * π * u else -(2 * π * u)) c b) 0 1 w) :
    WordIsotopic ((List.finRange n).map e) ((List.finRange n).map e) w
      (fullTurnWord o ((List.finRange n).map e)) := by
  classical
  have hπ := pi_pos
  set γ : ℝ → Level (Fin n) := fun u => turned (bif o then 2 * π * u else -(2 * π * u)) c b
  -- a step short against all distances
  obtain ⟨δ, hδ, hδ1, hδb⟩ : ∃ δ > 0, δ < (1 / 10 : ℝ) ∧
      ∀ i j, i ≠ j → |(b i).1.1| * δ < |(b i).1.1 - (b j).1.1| / 8 := by
    have hev : ∀ᶠ δ in nhds (0 : ℝ), δ < 1 / 10 ∧
        ∀ i j : Fin n, i ≠ j → |(b i).1.1| * δ < |(b i).1.1 - (b j).1.1| / 8 := by
      refine (eventually_lt_nhds (by norm_num)).and ?_
      simp only [Filter.eventually_all]
      intro i j hij
      refine (continuous_const.mul continuous_id).tendsto' 0 0 (by simp) |>.eventually_lt_const ?_
      have := abs_pos.2 (sub_ne_zero.2 (hmono.injective.ne hij))
      positivity
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε / 2, by positivity, (hball (by simp [abs_of_pos hε]; linarith)).1,
      (hball (by simp [abs_of_pos hε]; linarith)).2⟩
  obtain ⟨M, hMδ⟩ := exists_nat_gt (π / (2 * δ) + 1)
  have hM1 : 1 < M := by
    have : 0 ≤ π / (2 * δ) := by positivity
    have : (1 : ℝ) < M := by linarith
    exact_mod_cast this
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set t : ℕ → ℝ := fun k => (k : ℝ) / (4 * M) with ht
  have hstep : π / (2 * M) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have : π / (2 * δ) < M := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  have hγ : ∀ k, γ (t k) = turned (stepAngle o M k) c b := fun k => by
    have hφ : 2 * π * ((k : ℝ) / (4 * M)) = π * k / (2 * M) := by field_simp; ring
    simp only [γ, t, hφ, stepAngle]
  have hcut := isLevelWord_chainWord_turned (Coupon := Coupon) e o hax hmono c hδ1 hδb hM hstep
  set s := (List.finRange n).map e with hs
  set A := M + delay o with hA
  set B := 2 * M + delay o with hB
  set C := 3 * M + delay o with hC
  have hdelay : delay o ≤ 1 := by cases o <;> simp [delay]
  -- the word of one step
  have hchain : ∀ k ≤ 4 * M, chainWord (Coupon := Coupon) e γ t k =
      (if A ≤ k then halfTurnWord o s.reverse else []) ++
        ((if B ≤ k then curlsEachWord o s.reverse else []) ++
          if C ≤ k then halfTurnWord o s else []) := by
    intro k hk
    induction k with
    | zero =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rfl
    | succ k ih =>
      rw [chainWord, ih (by omega), hγ k, hγ (k + 1), stepWord_turn e o hax hmono c hM1
        (by omega),
        ← hs, ← hA, ← hB, ← hC]
      split_ifs <;> first | omega | simp
  have hends : ∀ k, k = 0 ∨ k = 4 * M → levelEnds e (γ (t k)) = s := by
    intro k hk
    rw [hγ, levelEnds, listing_step e hax hmono o hM (by omega) c, if_neg (by omega)]
  have h0 : γ (t 0) = γ 0 := by simp [t]
  have h1 : γ (t (4 * M)) = γ 1 := by simp only [t]; congr 1; push_cast; field_simp
  have := (h.wordIsotopic hcut).cast (h0 ▸ hends 0 (.inl rfl)) (h1 ▸ hends (4 * M) (.inr rfl))
  rw [hchain (4 * M) le_rfl, if_pos (by omega), if_pos (by omega), if_pos (by omega)] at this
  exact this

end Canon.Skein.RibbonLevel

end
