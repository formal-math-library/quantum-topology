/-
A certified bound of the quartic form of the potential at a saddle.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoreCertificate

/-!
# A bound of the quartic form at a saddle

The fourth derivative of the dilogarithm at an argument of the saddle is a multiple of
`π³ x (1 + x) (1 + 2 x)` with `x = e / (1 - e)`, so the quartic form of the potential along the
plane is near a rational tensor.  A multiple of `|w|⁴` less this form is a sum of squares of
quadratic forms up to a small error, which is checked entry by entry and bounds it from above.

## Main definitions

* `VolumeConjecture.ModularityAux.QuarticBound`: the data; `QuarticBound.check`: the test.

## Main results

* `QuarticBound.re_sum_pow_four_le`: the bound.
-/

noncomputable section

open Finset Matrix VolumeConjecture.Expansion
open VolumeConjecture.Expansion.GridTable (piUpper)
open scoped Real

namespace VolumeConjecture.ModularityAux

/-- The data of a bound of the quartic form: the bound in units of `π³ / 2⁴⁰`, the error of an
entry in the same units and the matrices of the quadratic forms in units of `2⁻²⁰`. -/
structure QuarticBound (n : ℕ) where
  /-- The bound. -/
  bound : ℕ
  /-- The error of an entry. -/
  error : ℕ
  /-- The quadratic forms. -/
  squares : List (Fin n → Fin n → ℤ)

variable {n : ℕ} {D : DilogData n}

open RatPair

namespace CoreCertificate

variable (C : CoreCertificate n D.numTerms) (P : PlaneData n)

/-- The coefficient of `x (1 + x) (1 + 2 x)` in the quartic form, in units of `π³`. -/
def quarticPair (j : Fin D.numTerms) (a b c d : Fin n) : ℚ × ℚ :=
  RatPair.mul (0, ((D.term j).sign : ℚ) / 3)
    (RatPair.mul (RatPair.mul (C.dir P j a) (C.dir P j b))
      (RatPair.mul (C.dir P j c) (C.dir P j d)))

/-- The pair near `x (1 + x) (1 + 2 x)`. -/
def valueCube (j : Fin D.numTerms) : ℚ × ℚ :=
  RatPair.mul (C.valueSq j) (C.value j + C.value j + (1, 0))

/-- Its error. -/
def errorCube (j : Fin D.numTerms) : ℚ :=
  C.errorSq j * (absBound (C.value j + C.value j + (1, 0)) + 2 * C.error j) +
    absBound (C.valueSq j) * (2 * C.error j)

end CoreCertificate

namespace QuarticBound

variable (Q : QuarticBound n) (C : CoreCertificate n D.numTerms) (P : PlaneData n)

/-- Three times the symmetric tensor of the sum of squares. -/
def squareEntry (a b c d : Fin n) : ℤ :=
  (Q.squares.map fun V => V a b * V c d + V a c * V b d + V a d * V b c).sum

/-- Three times the symmetric tensor of `|w|⁴`. -/
def normEntry (a b c d : Fin n) : ℤ :=
  (if a = b ∧ c = d then 1 else 0) + (if a = c ∧ b = d then 1 else 0) +
    if a = d ∧ b = c then 1 else 0

/-- The test of one entry. -/
def entryTest (a b c d : Fin n) : Bool :=
  decide (|(∑ j, RatPair.mul (C.quarticPair P j a b c d) (C.valueCube j)).1 * (3 * 2 ^ 40) +
      ((Q.squareEntry a b c d - Q.bound * normEntry a b c d : ℤ) : ℚ)| +
    (∑ j, absBound (C.quarticPair P j a b c d) * C.errorCube j) * (3 * 2 ^ 40) ≤
      3 * (Q.error : ℚ))

/-- The test. -/
def check : Bool :=
  decide (∀ V ∈ Q.squares, ∀ a b, V a b = V b a) &&
    decide (∀ a b c d, a ≤ b → b ≤ c → c ≤ d → Q.entryTest C P a b c d = true)

/-- An upper bound of the quartic form over `|w|⁴`. -/
def upper : ℚ := piUpper ^ 3 * (Q.bound + (n : ℚ) ^ 2 * Q.error) / 2 ^ 40

theorem upper_nonneg : 0 ≤ Q.upper :=
  div_nonneg (mul_nonneg (by norm_num [piUpper]) (by positivity)) (by positivity)

/-- A symmetric property of four indices from the ordered ones. -/
theorem forall_of_forall_le {p : Fin n → Fin n → Fin n → Fin n → Prop}
    (h12 : ∀ a b c d, p a b c d → p b a c d) (h23 : ∀ a b c d, p a b c d → p a c b d)
    (h34 : ∀ a b c d, p a b c d → p a b d c)
    (h : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → p a b c d) (a b c d : Fin n) : p a b c d := by
  have h1 : ∀ a b c d, a ≤ b → c ≤ d → a ≤ c → p a b c d := fun a b c d hab hcd hac => by
    rcases le_total b c with hbc | hcb
    · exact h a b c d hab hbc hcd
    rcases le_total b d with hbd | hdb
    · exact h23 _ _ _ _ (h a c b d hac hcb hbd)
    · exact h23 _ _ _ _ (h34 _ _ _ _ (h a c d b hac hcd hdb))
  have h2 : ∀ a b c d, a ≤ b → c ≤ d → p a b c d := fun a b c d hab hcd => by
    rcases le_total a c with hac | hca
    · exact h1 a b c d hab hcd hac
    · exact h23 _ _ _ _ (h12 _ _ _ _ (h34 _ _ _ _ (h23 _ _ _ _ (h1 c d a b hcd hab hca))))
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact h2 a b c d hab hcd
  · exact h34 _ _ _ _ (h2 a b d c hab hdc)
  · exact h12 _ _ _ _ (h2 b a c d hba hcd)
  · exact h12 _ _ _ _ (h34 _ _ _ _ (h2 b a d c hba hdc))

/-- The sum of a product over two pairs of indices. -/
theorem sum_pairs_mul (f g : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b * g c d = (∑ a, ∑ b, f a b) * ∑ c, ∑ d, g c d := by
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun b _ => by simp only [mul_sum]

/-- The three pairings of four indices against the products of four entries. -/
theorem sum_pairings_mul (f : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (f a b * f c d + f a c * f b d + f a d * f b c) *
        (w a * w b * (w c * w d)) = 3 * (∑ a, ∑ b, f a b * (w a * w b)) ^ 2 := by
  set g := fun a b => f a b * (w a * w b)
  have e1 : ∀ a b c d, (f a b * f c d + f a c * f b d + f a d * f b c) *
      (w a * w b * (w c * w d)) = g a b * g c d + g a c * g b d + g a d * g b c :=
    fun a b c d => by simp only [g]; ring
  have e2 : ∑ a, ∑ b, ∑ c, ∑ d, g a c * g b d = ∑ a, ∑ b, ∑ c, ∑ d, g a b * g c d :=
    sum_congr rfl fun a _ => sum_comm
  have e3 : ∑ a, ∑ b, ∑ c, ∑ d, g a d * g b c = ∑ a, ∑ b, ∑ c, ∑ d, g a b * g c d := by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
  simp only [e1, sum_add_distrib]
  rw [e2, e3, sum_pairs_mul]
  ring

variable {Q C P} {S : SaddleData n} {u : ℂ}

/-- The coefficient of the fourth power at the saddle. -/
theorem pi_cube_cos_div_sin_cube (hu : S.root.IsRoot u) (hS : S.check D = true)
    (j : Fin D.numTerms) :
    (π : ℂ) ^ 3 * Complex.cos (π * (D.term j).arg (S.point u)) /
        (12 * Complex.sin (π * (D.term j).arg (S.point u)) ^ 3) =
      (π : ℂ) ^ 3 * (Complex.I / 3) * (CoreCertificate.saddleValue S u j *
        (1 + CoreCertificate.saddleValue S u j) *
          (CoreCertificate.saddleValue S u j + CoreCertificate.saddleValue S u j + 1)) := by
  have h := CoreCertificate.logTermDeriv_arg hu hS j
  have h2 := CoreCertificate.pi_sq_div_sin_sq hu hS j
  rw [logTermDeriv_eq, Complex.exp_mul_I] at h
  set t := (D.term j).arg (S.point u)
  set x := CoreCertificate.saddleValue S u j
  have hsin : Complex.sin (π * t) ≠ 0 :=
    sin_pi_mul_ne_zero (SaddleData.mem_domain hu hS j).1 (SaddleData.mem_domain hu hS j).2
  have hcot : (π : ℂ) * Complex.cos (π * t) / Complex.sin (π * t) =
      -(π * Complex.I) * (x + x + 1) := by
    field_simp at h ⊢
    linear_combination h
  calc (π : ℂ) ^ 3 * Complex.cos (π * t) / (12 * Complex.sin (π * t) ^ 3)
      = π * Complex.cos (π * t) / Complex.sin (π * t) *
          ((π : ℂ) ^ 2 / Complex.sin (π * t) ^ 2) / 12 := by field_simp
    _ = _ := by rw [hcot, h2]; ring

/-- **The bound of the quartic form.** -/
theorem re_sum_pow_four_le (hu : S.root.IsRoot u) (hS : S.check D = true)
    (hv : ∀ j, Near (CoreCertificate.saddleValue S u j) (C.value j) (C.error j))
    (h : Q.check C P = true) (w : Fin n → ℝ) :
    (∑ j, ((D.term j).sign : ℂ) * ((π : ℂ) ^ 3 *
        Complex.cos (π * (D.term j).arg (S.point u)) /
          (12 * Complex.sin (π * (D.term j).arg (S.point u)) ^ 3)) *
        (∑ a, planeDir D (planeMatrix P.slantMatrix C.basisMatrix) j a * w a) ^ 4).re ≤
      (Q.upper : ℝ) * sqSum w ^ 2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsym, hentry⟩ := h
  set x := CoreCertificate.saddleValue S u
  set z := fun j => x j * (1 + x j) * (x j + x j + 1)
  have hz : ∀ j, Near (z j) (C.valueCube j) (C.errorCube j) := fun j => by
    refine (hv j).mul_one_add.mul ?_
    rw [Near, value_add, value_add, value_ofRat, Rat.cast_one,
      show x j + x j + 1 - (value (C.value j) + value (C.value j) + 1) =
        2 * (x j - value (C.value j)) by ring, norm_mul, Complex.norm_two]
    push_cast
    exact mul_le_mul_of_nonneg_left (hv j) two_pos.le
  set t := fun a b c d => (∑ j, value (C.quarticPair P j a b c d) * z j).re * (3 * 2 ^ 40) +
    (Q.squareEntry a b c d : ℝ) - (Q.bound : ℝ) * normEntry a b c d with ht
  have hp : ∀ j a b c d, value (C.quarticPair P j a b c d) =
      ((D.term j).sign : ℂ) * (Complex.I / 3) *
        (value (C.dir P j a) * value (C.dir P j b) *
          (value (C.dir P j c) * value (C.dir P j d))) := fun j a b c d => by
    rw [CoreCertificate.quarticPair, value_mul, value_mul, value_mul, value_mul,
      show value (0, ((D.term j).sign : ℚ) / 3) = ((D.term j).sign : ℂ) * (Complex.I / 3) by
        simp [value_eq]; ring]
  have hsq : ∀ (g : (Fin n → Fin n → ℤ) → ℤ) (f : (Fin n → Fin n → ℤ) → ℤ),
      (∀ V ∈ Q.squares, f V = g V) → (Q.squares.map f).sum = (Q.squares.map g).sum :=
    fun g f hfg => congrArg List.sum (List.map_congr_left hfg)
  have hT : ∀ a b c d, |t a b c d| ≤ 3 * (Q.error : ℝ) := by
    intro a b c d
    revert a b c d
    refine forall_of_forall_le ?_ ?_ ?_ fun a b c d hab hbc hcd => ?_
    · intro a b c d h
      refine le_of_eq_of_le (congrArg abs ?_) h
      simp only [ht, squareEntry]
      rw [hsq (fun V => V a b * V c d + V a c * V b d + V a d * V b c) _ fun V hV => by
        simp only [hsym V hV b a]
        ring,
        show normEntry b a c d = normEntry a b c d by
          simp [normEntry, eq_comm, and_comm, add_comm, add_left_comm],
        sum_congr rfl fun j _ => show value (C.quarticPair P j b a c d) * z j =
          value (C.quarticPair P j a b c d) * z j by simp only [hp]; ring]
    · intro a b c d h
      refine le_of_eq_of_le (congrArg abs ?_) h
      simp only [ht, squareEntry]
      rw [hsq (fun V => V a b * V c d + V a c * V b d + V a d * V b c) _ fun V hV => by
        simp only [hsym V hV c b]
        ring,
        show normEntry a c b d = normEntry a b c d by
          simp [normEntry, eq_comm, add_comm],
        sum_congr rfl fun j _ => show value (C.quarticPair P j a c b d) * z j =
          value (C.quarticPair P j a b c d) * z j by simp only [hp]; ring]
    · intro a b c d h
      refine le_of_eq_of_le (congrArg abs ?_) h
      simp only [ht, squareEntry]
      rw [hsq (fun V => V a b * V c d + V a c * V b d + V a d * V b c) _ fun V hV => by
        simp only [hsym V hV d c]
        ring,
        show normEntry a b d c = normEntry a b c d by
          simp [normEntry, eq_comm, add_comm, add_left_comm],
        sum_congr rfl fun j _ => show value (C.quarticPair P j a b d c) * z j =
          value (C.quarticPair P j a b c d) * z j by simp only [hp]; ring]
    · have hq := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true (hentry a b c d hab hbc hcd))
      have hn := (near_sum univ fun j _ =>
        (hz j).mul_left (C.quarticPair P j a b c d)).abs_re_sub_le
      set r := (∑ j, RatPair.mul (C.quarticPair P j a b c d) (C.valueCube j)).1
      simp only [Rat.cast_add, Rat.cast_abs, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
        Rat.cast_pow, Rat.cast_ofNat] at hq
      push_cast at hq
      rw [show t a b c d = ((∑ j, value (C.quarticPair P j a b c d) * z j).re - (r : ℝ)) *
          (3 * 2 ^ 40) + ((r : ℝ) * (3 * 2 ^ 40) + ((Q.squareEntry a b c d : ℝ) -
            (Q.bound : ℝ) * normEntry a b c d)) by simp only [ht]; ring]
      refine (abs_add_le _ _).trans (le_trans ?_ hq)
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 3 * 2 ^ 40 by positivity), add_comm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
  set W := fun a b c d => w a * w b * (w c * w d)
  set Z := ∑ a, ∑ b, ∑ c, ∑ d, (∑ j, value (C.quarticPair P j a b c d) * z j).re * W a b c d
    with hZ
  have hform : (∑ j, ((D.term j).sign : ℂ) * ((π : ℂ) ^ 3 *
      Complex.cos (π * (D.term j).arg (S.point u)) /
        (12 * Complex.sin (π * (D.term j).arg (S.point u)) ^ 3)) *
      (∑ a, planeDir D (planeMatrix P.slantMatrix C.basisMatrix) j a * w a) ^ 4).re =
      π ^ 3 * Z := by
    have e : ∀ j, (∑ a, planeDir D (planeMatrix P.slantMatrix C.basisMatrix) j a * (w a : ℂ)) ^ 4 =
        ∑ a, ∑ b, ∑ c, ∑ d, value (C.dir P j a) * value (C.dir P j b) *
          (value (C.dir P j c) * value (C.dir P j d)) * (W a b c d : ℂ) := fun j => by
      simp only [CoreCertificate.planeDir_eq, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      simp only [W]
      push_cast
      ring
    have e' : ∑ j, ((D.term j).sign : ℂ) * ((π : ℂ) ^ 3 *
        Complex.cos (π * (D.term j).arg (S.point u)) /
          (12 * Complex.sin (π * (D.term j).arg (S.point u)) ^ 3)) *
        (∑ a, planeDir D (planeMatrix P.slantMatrix C.basisMatrix) j a * w a) ^ 4 =
        ((π ^ 3 : ℝ) : ℂ) * ∑ a, ∑ b, ∑ c, ∑ d,
          (∑ j, value (C.quarticPair P j a b c d) * z j) * (W a b c d : ℂ) := by
      simp only [e, hp, pi_cube_cos_div_sin_cube hu hS, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun d _ => sum_congr rfl fun j _ => ?_
      simp only [z, x]
      push_cast
      ring
    rw [e', Complex.re_ofReal_mul, hZ]
    simp only [Complex.re_sum, Complex.re_mul_ofReal]
  have hW : ∑ a, ∑ b, ∑ c, ∑ d, |W a b c d| = (∑ a, |w a|) ^ 4 := by
    simp only [W, abs_mul, sum_pairs_mul (fun a b => |w a| * |w b|) fun c d => |w c| * |w d|,
      ← sum_mul_sum]
    ring
  have hl1 : (∑ a, |w a|) ^ 4 ≤ (n : ℝ) ^ 2 * sqSum w ^ 2 := by
    rw [← mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ 2
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) fun a => |w a|
    simpa [sqSum] using h
  have hnorm : ∑ a, ∑ b, ∑ c, ∑ d, (normEntry a b c d : ℝ) * W a b c d = 3 * sqSum w ^ 2 := by
    have h := sum_pairings_mul (fun a b : Fin n => if a = b then (1 : ℝ) else 0) w
    rw [show (∑ a, ∑ b, (if a = b then (1 : ℝ) else 0) * (w a * w b)) = sqSum w by
      simp [sqSum, sq]] at h
    rw [← h]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    simp only [normEntry, W, ite_and]
    push_cast
    congr 1
    split_ifs <;> simp
  have hsquares : 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, (Q.squareEntry a b c d : ℝ) * W a b c d := by
    simp only [squareEntry]
    induction Q.squares with
    | nil => simp
    | cons V L ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, add_mul,
        sum_add_distrib] at ih ⊢
      refine add_nonneg ?_ ih
      have h := sum_pairings_mul (fun a b => (V a b : ℝ)) w
      simp only [add_mul, sum_add_distrib] at h
      rw [h]
      positivity
  have htotal : ∑ a, ∑ b, ∑ c, ∑ d, t a b c d * W a b c d ≤
      3 * (Q.error : ℝ) * (∑ a, |w a|) ^ 4 := by
    rw [← hW]
    simp only [mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => sum_le_sum fun d _ => ?_
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hT a b c d) (abs_nonneg _)))
  have hexp : ∑ a, ∑ b, ∑ c, ∑ d, t a b c d * W a b c d = Z * (3 * 2 ^ 40) +
      ∑ a, ∑ b, ∑ c, ∑ d, (Q.squareEntry a b c d : ℝ) * W a b c d -
        Q.bound * (3 * sqSum w ^ 2) := by
    simp only [← hnorm, hZ, ht, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    ring
  have hle : Z * 2 ^ 40 ≤ ((Q.bound : ℝ) + (n : ℝ) ^ 2 * Q.error) * sqSum w ^ 2 := by
    have := mul_le_mul_of_nonneg_left hl1 (Nat.cast_nonneg (α := ℝ) Q.error)
    linarith
  rw [hform, upper]
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ Real.pi_pos.le GridTable.between_pi.2 3) (by positivity))

end QuarticBound

end VolumeConjecture.ModularityAux

end
