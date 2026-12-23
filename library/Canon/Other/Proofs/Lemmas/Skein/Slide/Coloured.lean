import Canon.Other.Proofs.Lemmas.Skein.Slide.Absorption

/-!
# Sliding a coloured curve over the Kirby colour

With the third relation `Y Z = q Z Y + (q³ - q) X` and modulo what a functional kills, the Kirby
colour `Ω` of the core is an eigenvector of the core, and the colours `S m (Y)` beside it are
eigenvectors too. So `S m (-A³ Z)` beside `Ω` is `(-1) ^ m A ^ (m ^ 2 + 2 m)` times `S m (Y)`
beside `Ω`, up to the sign `s ^ m`: a curve of any colour slides, with the twist of its colour.
-/

noncomputable section

open Polynomial

namespace Canon.Skein.Slide

variable {R : Type*} [CommRing R] (q : Rˣ) {B : Type*} [Ring B] [Algebra R B]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- The eigenvalue `-(q ^ (k + 1) + q ^ (-k - 1))` of a meridian round the colour `k`. -/
def meridianValue (k : ℕ) : R := -((q : R) ^ (k + 1) + (↑q⁻¹ : R) ^ (k + 1))

/-- The coefficient `s ^ j (-1) ^ j [j + 1]` of the colour `j` in the Kirby colour. -/
def kirbyWeight (s : R) (j : ℕ) : R := s ^ j * ((-1) ^ j * weight q j)

/-- The Kirby colour of the core with the colours below `n` and the sign `s`. -/
def kirbyElement (X : B) (s : R) (n : ℕ) : B :=
  ∑ j ∈ Finset.range n, kirbyWeight q s j • colour R X j

/-- The core times a partial Kirby colour. -/
theorem mul_kirbyElement (X : B) {s : R} (hs : s * s = 1) (m : ℕ) :
    X * kirbyElement q X s (m + 1) =
      (s * -((q : R) + ↑q⁻¹)) • kirbyElement q X s (m + 1) +
        kirbyWeight q s m • colour R X (m + 1 : ℕ) -
          kirbyWeight q s (m + 1) • colour R X (m : ℕ) := by
  induction m with
  | zero =>
    simp [kirbyElement, kirbyWeight, weight, colour_zero, colour_one]
  | succ m ih =>
    have hw : kirbyWeight q s (m + 2) =
        s * -((q : R) + ↑q⁻¹) * kirbyWeight q s (m + 1) - kirbyWeight q s m := by
      simp only [kirbyWeight, weight_add_two, pow_succ]
      linear_combination
        -((s ^ m * (-1) ^ m : R) * weight q m) * hs
    rw [kirbyElement, Finset.sum_range_succ, ← kirbyElement, mul_add, ih, mul_smul_comm]
    push_cast
    rw [show ((m : ℤ) + 1 + 1) = (m : ℤ) + 2 by ring, mul_colour, hw]
    module

variable (f : B →ₗ[R] M) {X Y Z : B}

/-- Where a functional kills `S n (X)` anywhere, and `[n + 1] = 0`, the Kirby colour is an
eigenvector of the core. -/
theorem map_mul_kirbyElement {n : ℕ} {s : R} (hs : s * s = 1) (hw : weight q n = 0)
    (hk : ∀ P Q : B, f (P * colour R X n * Q) = 0) (P : B) :
    f (P * (X * kirbyElement q X s n)) =
      (s * -((q : R) + ↑q⁻¹)) • f (P * kirbyElement q X s n) := by
  rcases n with _ | m
  · simp [kirbyElement]
  · have h := hk P 1
    rw [mul_one] at h
    rw [mul_kirbyElement q X hs, mul_sub, mul_add, map_sub, map_add, mul_smul_comm, mul_smul_comm,
      mul_smul_comm, map_smul, map_smul, map_smul, h]
    simp [kirbyWeight, hw]

/-- Beside the Kirby colour the band sum has `s` times the value of the curve. -/
theorem map_band_kirbyElement {n : ℕ} {s : R} (hs : s * s = 1) (h : Relations q X Y Z)
    (hc : ∀ m : M, (1 - (↑q⁻¹ : R) ^ 2) • m = 0 → m = 0)
    (hc' : ∀ m : M, (1 - (q : R) ^ 2) • m = 0 → m = 0)
    (hk : ∀ P Q : B, f (P * colour R X n * Q) = 0) (P : B) :
    f (P * (Z * kirbyElement q X s n)) = s • f (P * (Y * kirbyElement q X s n)) := by
  set g : B →ₗ[R] M := f.comp (LinearMap.mulLeft R P)
  have hl : ∀ W, g (colour R X n * W) = 0 := fun W => by
    simpa [g, mul_assoc] using hk P W
  have hr : ∀ W, g (W * colour R X n) = 0 := fun W => by
    simpa [g, mul_assoc] using hk (P * W) 1
  have h₂ : g (leftover q X Z Y n) = 0 := by
    rw [← leftover_inv]
    exact map_leftover_eq_zero q⁻¹ g h.swap (by simpa using hc') (hl Z) (hr Z)
  have := sum_signed_eq q g hs (map_leftover_eq_zero q g h hc (hl Y) (hr Y)) h₂
  simp only [g, LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
  simp only [kirbyElement, kirbyWeight, Finset.mul_sum, mul_smul_comm, map_sum, map_smul]
  rw [this, smul_smul, hs, one_smul]

/-- The hypotheses of a coloured slide: the relations of the slide with the relation between the
two curves, and a functional that kills `S n (X)` anywhere, where `[n + 1] = 0`. -/
structure ColouredSlide (X Y Z : B) (n : ℕ) : Prop where
  relations : Relations q X Y Z
  mul_third : Y * Z = (q : R) • (Z * Y) + ((q : R) ^ 3 - q) • X
  weight_eq_zero : weight q n = 0
  cancel : ∀ m : M, (1 - (↑q⁻¹ : R) ^ 2) • m = 0 → m = 0
  cancel' : ∀ m : M, (1 - (q : R) ^ 2) • m = 0 → m = 0
  kills : ∀ P W : B, f (P * colour R X n * W) = 0

/-- The next colour of a curve times an element. -/
theorem colour_succ_mul (W b : B) (k : ℕ) :
    colour R W (k + 1 : ℕ) * b =
      W * (colour R W k * b) - colour R W ((k : ℤ) - 1) * b := by
  have h := mul_colour (R := R) W ((k : ℤ) - 1)
  rw [sub_add_cancel, show (k : ℤ) - 1 + 2 = (k + 1 : ℕ) by push_cast; ring] at h
  rw [← mul_assoc, h, add_mul, add_sub_cancel_right]

/-- Beside the Kirby colour the colours of the curve are eigenvectors of the core, and the band
sum sends each to its two neighbours. -/
theorem map_mul_colour_kirbyElement {n : ℕ} (h : ColouredSlide q f X Y Z n) {s : R}
    (hs : s * s = 1) (k : ℕ) (P : B) :
    f (P * (X * (colour R Y k * kirbyElement q X s n))) =
        (s * meridianValue q k) • f (P * (colour R Y k * kirbyElement q X s n)) ∧
      f (P * (Z * (colour R Y k * kirbyElement q X s n))) =
        (s * (↑q⁻¹ : R) ^ k) • f (P * (colour R Y (k + 1 : ℕ) * kirbyElement q X s n)) +
          (s * (q : R) ^ (k + 2)) •
            f (P * (colour R Y ((k : ℤ) - 1) * kirbyElement q X s n)) := by
  induction k using Nat.strong_induction_on generalizing P with
  | _ k ih =>
  rcases k with _ | k
  · 
    have h1 : colour R Y (-1) = 0 := by simp [colour]
    refine ⟨?_, ?_⟩
    · simpa [colour_zero, meridianValue] using
        map_mul_kirbyElement q f hs h.weight_eq_zero h.kills P
    · simpa [colour_zero, colour_one, h1] using
        map_band_kirbyElement q f hs h.relations h.cancel h.cancel' h.kills P
  · set Ω := kirbyElement q X s n
    have hz : Z * Y = (↑q⁻¹ : R) • (Y * Z) - (↑q⁻¹ * ((q : R) ^ 3 - q)) • X := by
      rw [h.mul_third, smul_add, smul_smul, smul_smul, Units.inv_mul, one_smul,
        add_sub_cancel_right]
    obtain ⟨hX, hZ⟩ := ih k (Nat.lt_succ_self k) P
    obtain ⟨hX', hZ'⟩ := ih k (Nat.lt_succ_self k) (P * Y)
    rw [mul_assoc] at hX' hZ'
    simp only [mul_assoc] at hX' hZ'
    have hq : (↑q⁻¹ : R) * q = 1 := q.inv_mul
    -- the products of the curve with the neighbouring colours
    have y₀ : Y * (colour R Y k * Ω) =
        colour R Y (k + 1 : ℕ) * Ω + colour R Y ((k : ℤ) - 1) * Ω := by
      rw [colour_succ_mul, sub_add_cancel]
    have y₁ : Y * (colour R Y (k + 1 : ℕ) * Ω) =
        colour R Y (k + 2 : ℕ) * Ω + colour R Y (k : ℕ) * Ω := by
      rw [colour_succ_mul Y Ω (k + 1)]
      push_cast
      rw [add_sub_cancel_right, sub_add_cancel]
    -- the core and the band sum on the colour below
    have hlow : f (P * (X * (colour R Y ((k : ℤ) - 1) * Ω))) =
          (s * -((q : R) ^ k + (↑q⁻¹ : R) ^ k)) •
            f (P * (colour R Y ((k : ℤ) - 1) * Ω)) ∧
        f (P * (Z * (colour R Y ((k : ℤ) - 1) * Ω))) =
          (s * (q : R) * (↑q⁻¹ : R) ^ k) • f (P * (colour R Y (k : ℕ) * Ω)) +
            (s * (q : R) ^ (k + 1)) • f (P * (colour R Y ((k : ℤ) - 2) * Ω)) := by
      rcases k with _ | j
      · have h1 : colour R Y (-1) = 0 := by simp [colour]
        have h2 : colour R Y (-2) = -1 := by simp [colour, Chebyshev.S_neg_two]
        simp [h1, h2, colour_zero]
      · obtain ⟨a, b⟩ := ih j (by omega) P
        push_cast
        rw [add_sub_cancel_right, show (j : ℤ) + 1 - 2 = (j : ℤ) - 1 by ring]
        refine ⟨by simpa [meridianValue] using a, b.trans ?_⟩
        push_cast
        match_scalars <;> first
          | ring1
          | linear_combination -(s * (↑q⁻¹ : R) ^ j) * hq
    refine ⟨?_, ?_⟩
    · rw [colour_succ_mul Y Ω k, mul_sub X, ← mul_assoc X, h.relations.mul_first, add_mul,
        smul_mul_assoc, smul_mul_assoc, mul_assoc Y, mul_sub, mul_add, mul_smul_comm,
        mul_smul_comm, map_sub, map_add, map_smul, map_smul, hX', hZ, hlow.1,
        ← colour_succ_mul Y Ω k, y₀, mul_add, map_add]
      simp only [meridianValue, pow_succ]
      match_scalars
      · linear_combination -(s * (↑q⁻¹ : R) ^ k) * hq
      · linear_combination (-(s * (↑q⁻¹ : R) ^ k) - s * (q : R) ^ k * (↑q⁻¹ * q + 1)) * hq
    · rw [colour_succ_mul Y Ω k, mul_sub Z, ← mul_assoc Z, hz, sub_mul,
        smul_mul_assoc, smul_mul_assoc, mul_assoc Y, mul_sub, mul_sub, mul_smul_comm,
        mul_smul_comm, map_sub, map_sub, map_smul, map_smul, hX, hZ', hlow.2,
        y₁]
      have y₂ : Y * (colour R Y ((k : ℤ) - 1) * Ω) =
          colour R Y (k : ℕ) * Ω + colour R Y ((k : ℤ) - 2) * Ω := by
        rw [← mul_assoc, ← sub_add_cancel ((k : ℤ) - 1) 1, mul_colour, add_mul]
        ring_nf
      rw [y₂, mul_add, mul_add, map_add, map_add, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) by simp]
      simp only [meridianValue, pow_succ]
      match_scalars
      · ring
      · linear_combination (s * (q : R) ^ k * q +
          ((q : R) ^ 2 - 1) * (s * ((q : R) ^ k * q + (↑q⁻¹ : R) ^ k * ↑q⁻¹)) +
          s * (q : R) * (↑q⁻¹ : R) ^ k) * hq
      · linear_combination (s * (q : R) ^ k * q) * hq

/-- The twist `(-1) ^ m A ^ (m ^ 2 + 2 m)` of the colour `m`. -/
def twistValue (A : Rˣ) (m : ℕ) : R := (-1) ^ m * (A : R) ^ (m ^ 2 + 2 * m)

/-- The coloured slide: beside the Kirby colour the colour `m` of `-A³ Z` is the twist of the
colour times that colour of `Y`, up to `s ^ m`. -/
theorem map_colour_band (A : Rˣ) {n : ℕ} (h : ColouredSlide (A⁻¹ ^ 2) f X Y Z n) {s : R}
    (hs : s * s = 1) : ∀ (m : ℕ) (P : B),
    f (P * (colour R ((-(A : R) ^ 3) • Z) m * kirbyElement (A⁻¹ ^ 2) X s n)) =
      (s ^ m * twistValue A m) • f (P * (colour R Y m * kirbyElement (A⁻¹ ^ 2) X s n))
  | 0, P => by simp [colour_zero, twistValue]
  | 1, P => by
    have := (map_mul_colour_kirbyElement (A⁻¹ ^ 2) f h hs 0 P).2
    have h1 : colour R Y (-1) = 0 := by simp [colour]
    simp [colour_zero, colour_one, h1] at this ⊢
    rw [this, smul_smul]
    simp [twistValue, mul_comm]
  | m + 2, P => by
    set Ω := kirbyElement (A⁻¹ ^ 2) X s n
    have a := map_colour_band A h hs (m + 1)
    have b := map_colour_band A h hs m P
    rw [colour_succ_mul _ Ω (m + 1), mul_sub, map_sub, smul_mul_assoc, mul_smul_comm, map_smul,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by simp, b, ← mul_assoc, a,
      mul_assoc, (map_mul_colour_kirbyElement (A⁻¹ ^ 2) f h hs (m + 1) P).2,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by simp]
    simp only [twistValue, inv_pow, inv_inv, Units.val_pow_eq_pow_val]
    have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
    have hB' : (↑A⁻¹ : R) ^ (2 * m + 6) * (A : R) ^ (2 * m + 6) = 1 := by
      rw [← mul_pow, mul_comm (↑A⁻¹ : R), hA, one_pow]
    match_scalars
    · ring
    · linear_combination
        (s ^ (m + 2) * (-1) ^ m * (A : R) ^ (m ^ 2 + 2 * m)) * hB' +
          (s ^ m * (-1) ^ m * (A : R) ^ (m ^ 2 + 2 * m)) * hs

end Canon.Skein.Slide
