import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Series whose coefficients are polynomial functions of bounded degree

A function on an abelian group has degree less than `n` when all its differences of order `n`
vanish. A family of series has excess `d` when the coefficient of `h ^ j` has degree at most
`2 j - d`. These families multiply with the excesses adding, and a translation changes a family
by one of excess one more.

## Main definitions

* `Canon.Perturbative.DegreeLT`
* `Canon.Perturbative.HasExcess`

## Main results

* `Canon.Perturbative.DegreeLT.mul`, `Canon.Perturbative.DegreeLT.sum_interval`
* `Canon.Perturbative.HasExcess.mul`, `Canon.Perturbative.hasExcess_rescale_exp`
-/

noncomputable section

open Finset PowerSeries

namespace Canon.Perturbative

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- All differences of order `n` of the function vanish. -/
def DegreeLT : ℕ → (V → ℚ) → Prop
  | 0, f => f = 0
  | n + 1, f => ∀ s, DegreeLT n (fwdDiff s f)

theorem degreeLT_zero : ∀ n, DegreeLT n (0 : V → ℚ)
  | 0 => rfl
  | n + 1 => fun s => by
    rw [show fwdDiff s (0 : V → ℚ) = 0 from funext fun v => sub_self 0]
    exact degreeLT_zero n

theorem DegreeLT.add : ∀ {n : ℕ} {f g : V → ℚ}, DegreeLT n f → DegreeLT n g → DegreeLT n (f + g)
  | 0, _, _, hf, hg => by simp only [DegreeLT] at hf hg ⊢; rw [hf, hg, add_zero]
  | n + 1, f, g, hf, hg => fun s => by rw [fwdDiff_add]; exact (hf s).add (hg s)

theorem DegreeLT.const_mul (r : ℚ) :
    ∀ {n : ℕ} {f : V → ℚ}, DegreeLT n f → DegreeLT n (r • f)
  | 0, _, hf => by simp only [DegreeLT] at hf ⊢; rw [hf, smul_zero]
  | n + 1, f, hf => fun s => by rw [fwdDiff_const_smul]; exact (hf s).const_mul r

theorem DegreeLT.neg {n : ℕ} {f : V → ℚ} (hf : DegreeLT n f) : DegreeLT n (-f) := by
  simpa using hf.const_mul (-1)

theorem DegreeLT.sub {n : ℕ} {f g : V → ℚ} (hf : DegreeLT n f) (hg : DegreeLT n g) :
    DegreeLT n (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem DegreeLT.finsetSum {ι : Type*} {n : ℕ} (t : Finset ι) {f : ι → V → ℚ}
    (hf : ∀ i ∈ t, DegreeLT n (f i)) : DegreeLT n (∑ i ∈ t, f i) :=
  sum_induction f (DegreeLT n) (fun _ _ => DegreeLT.add) (degreeLT_zero n) hf

theorem DegreeLT.succ : ∀ {n : ℕ} {f : V → ℚ}, DegreeLT n f → DegreeLT (n + 1) f
  | 0, _, hf => fun s => by
    simp only [DegreeLT] at hf
    rw [hf]
    exact funext fun _ => sub_self 0
  | _ + 1, _, hf => fun s => (hf s).succ

theorem DegreeLT.mono {a b : ℕ} (h : a ≤ b) {f : V → ℚ} (hf : DegreeLT a f) : DegreeLT b f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.succ

theorem degreeLT_one_const (r : ℚ) : DegreeLT 1 (fun _ : V => r) :=
  fun _ => funext fun _ => sub_self r

/-- An additive function has degree at most one. -/
theorem degreeLT_two_addMonoidHom (L : V →+ ℚ) : DegreeLT 2 (L : V → ℚ) := fun s => by
  rw [show fwdDiff s (L : V → ℚ) = fun _ => L s from funext fun v => by simp [fwdDiff]]
  exact degreeLT_one_const _

/-- A composite with an affine map keeps the degree. -/
theorem DegreeLT.comp {φ : W → V} {L : W → V} (hφ : ∀ w s, φ (w + s) = φ w + L s) :
    ∀ {n : ℕ} {f : V → ℚ}, DegreeLT n f → DegreeLT n (f ∘ φ)
  | 0, _, hf => by simp only [DegreeLT] at hf ⊢; rw [hf]; rfl
  | n + 1, f, hf => fun s => by
    rw [show fwdDiff s (f ∘ φ) = fwdDiff (L s) f ∘ φ from funext fun w => by
      simp [fwdDiff, hφ]]
    exact (hf (L s)).comp hφ

theorem DegreeLT.translate {n : ℕ} {f : V → ℚ} (hf : DegreeLT n f) (t : V) :
    DegreeLT n fun v => f (v + t) :=
  hf.comp (φ := fun v => v + t) (L := id) fun w s => by simp [add_right_comm]

/-- A translation lowers the degree by one. -/
theorem DegreeLT.sub_translate {n : ℕ} {f : V → ℚ} (hf : DegreeLT n f) (t : V) :
    DegreeLT (n - 1) ((fun v => f (v + t)) - f) := by
  cases n with
  | zero => exact (hf.translate t).sub hf
  | succ n => exact hf t

/-- Degrees add in a product. -/
theorem DegreeLT.mul : ∀ {a b : ℕ} {f g : V → ℚ},
    DegreeLT (a + 1) f → DegreeLT (b + 1) g → DegreeLT (a + b + 1) (f * g)
  | a, b, f, g, hf, hg => fun s => by
    rw [show fwdDiff s (f * g) =
      fwdDiff s f * (fun v => g (v + s)) + f * fwdDiff s g from funext fun v => by
        simp [fwdDiff]; ring]
    refine DegreeLT.add ?_ ?_
    · match a with
      | 0 => rw [show fwdDiff s f = 0 from hf s, zero_mul]; exact degreeLT_zero _
      | a + 1 =>
        rw [show a + 1 + b = a + b + 1 by ring]
        exact DegreeLT.mul (hf s) (hg.translate s)
    · match b with
      | 0 => rw [show fwdDiff s g = 0 from hg s, mul_zero]; exact degreeLT_zero _
      | b + 1 =>
        rw [show a + (b + 1) = a + b + 1 by ring]
        exact DegreeLT.mul hf (hg s)
  termination_by a b => a + b

theorem DegreeLT.pow {a : ℕ} {f : V → ℚ} (hf : DegreeLT (a + 1) f) :
    ∀ k : ℕ, DegreeLT (k * a + 1) (f ^ k)
  | 0 => by rw [zero_mul, pow_zero]; exact degreeLT_one_const 1
  | k + 1 => by rw [pow_succ, add_mul, one_mul]; exact (hf.pow k).mul hf

/-- The sum over an interval from zero, continued to all ends by its recursion. -/
def intervalSum (g : ℤ → ℚ) : ℤ → ℚ
  | Int.ofNat N => ∑ i ∈ range N, g i
  | Int.negSucc N => -∑ i ∈ range (N + 1), g (-(i : ℤ) - 1)

theorem intervalSum_add_one (g : ℤ → ℚ) (N : ℤ) :
    intervalSum g (N + 1) = intervalSum g N + g N := by
  obtain N | (_ | N) := N
  · exact sum_range_succ (fun i : ℕ => g i) N
  · simp [intervalSum]
  · rw [show Int.negSucc (N + 1) + 1 = Int.negSucc N from rfl, intervalSum, intervalSum,
      sum_range_succ _ (N + 1), show Int.negSucc (N + 1) = -((N + 1 : ℕ) : ℤ) - 1 by
        rw [Int.negSucc_eq]; push_cast; ring]
    ring

/-- Summing over an interval in one variable adds one to the degree. -/
theorem DegreeLT.sum_interval :
    ∀ {n : ℕ} {f : V × ℤ → ℚ}, DegreeLT n f →
      DegreeLT (n + 1) fun p : V × ℤ => intervalSum (fun i => f (p.1, i)) p.2 := by
  intro n
  induction n with
  | zero =>
    intro f hf s
    simp only [DegreeLT] at hf ⊢
    subst hf
    funext p
    have : ∀ N, intervalSum (fun _ => (0 : ℚ)) N = 0 := fun N => by cases N <;> simp [intervalSum]
    simp [fwdDiff, this]
  | succ n ih =>
    intro f hf
    set G : V × ℤ → ℚ := fun p => intervalSum (fun i => f (p.1, i)) p.2
    -- a step along the interval is the summand, a step across it the sum of the differences
    have hstep : ∀ t : ℤ, DegreeLT (n + 1) (fwdDiff ((0 : V), t) G) := fun t => by
      induction t using Int.induction_on with
      | zero =>
        rw [show fwdDiff ((0 : V), (0 : ℤ)) G = 0 from funext fun p => by
          simp [fwdDiff, Prod.add_def]]
        exact degreeLT_zero _
      | succ k hk =>
        rw [show fwdDiff ((0 : V), (k : ℤ) + 1) G = fwdDiff ((0 : V), (k : ℤ)) G +
          fun p => f (p + ((0 : V), (k : ℤ))) from funext fun p => by
            simp [fwdDiff, G, Prod.add_def, ← add_assoc, intervalSum_add_one]; ring]
        exact hk.add (hf.translate _)
      | pred k hk =>
        rw [show fwdDiff ((0 : V), -(k : ℤ) - 1) G = fwdDiff ((0 : V), -(k : ℤ)) G -
          fun p => f (p + ((0 : V), -(k : ℤ) - 1)) from funext fun p => by
            have h := intervalSum_add_one (fun i => f (p.1, i)) (p.2 + (-(k : ℤ) - 1))
            rw [show p.2 + (-(k : ℤ) - 1) + 1 = p.2 + -(k : ℤ) by ring] at h
            simp [fwdDiff, G, Prod.add_def, h]; ring]
        exact hk.sub (hf.translate _)
    intro s
    rw [show fwdDiff s G = (fun p => fwdDiff ((0 : V), s.2) G (p + (s.1, (0 : ℤ)))) +
      fwdDiff (s.1, (0 : ℤ)) G from funext fun p => by
        simp [fwdDiff, add_assoc]]
    refine ((hstep s.2).translate _).add ?_
    rw [show fwdDiff (s.1, (0 : ℤ)) G =
      fun p => intervalSum (fun i => fwdDiff (s.1, (0 : ℤ)) f (p.1, i)) p.2 from funext fun p => by
        simp only [fwdDiff, G, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]
        generalize p.2 = N
        cases N <;> simp [intervalSum, sum_sub_distrib]; ring]
    exact ih (hf _)

/-- The coefficient of `h ^ j` has degree at most `2 j - d`. -/
def HasExcess (d : ℤ) (F : V → ℚ⟦X⟧) : Prop :=
  ∀ j : ℕ, DegreeLT (2 * (j : ℤ) + 1 - d).toNat fun v => coeff j (F v)

variable {d e : ℤ} {F G : V → ℚ⟦X⟧}

theorem HasExcess.mono (hF : HasExcess d F) (h : e ≤ d) : HasExcess e F :=
  fun j => (hF j).mono (by omega)

theorem HasExcess.add (hF : HasExcess d F) (hG : HasExcess d G) : HasExcess d (F + G) :=
  fun j => by
    rw [show (fun v => coeff j ((F + G) v)) = (fun v => coeff j (F v)) + fun v => coeff j (G v)
      from funext fun v => map_add (coeff j) _ _]
    exact (hF j).add (hG j)

theorem HasExcess.sub (hF : HasExcess d F) (hG : HasExcess d G) : HasExcess d (F - G) :=
  fun j => by
    rw [show (fun v => coeff j ((F - G) v)) = (fun v => coeff j (F v)) - fun v => coeff j (G v)
      from funext fun v => map_sub (coeff j) _ _]
    exact (hF j).sub (hG j)

/-- The excess bounds add in a product. -/
theorem DegreeLT.mul_excess {a b : ℕ} {d e : ℤ} {f g : V → ℚ}
    (hf : DegreeLT (2 * (a : ℤ) + 1 - d).toNat f) (hg : DegreeLT (2 * (b : ℤ) + 1 - e).toNat g) :
    DegreeLT (2 * ((a + b : ℕ) : ℤ) + 1 - (d + e)).toNat (f * g) := by
  match ha : (2 * (a : ℤ) + 1 - d).toNat, hb : (2 * (b : ℤ) + 1 - e).toNat with
  | 0, _ =>
    rw [ha] at hf
    rw [hf, zero_mul]
    exact degreeLT_zero _
  | _, 0 =>
    rw [hb] at hg
    rw [hg, mul_zero]
    exact degreeLT_zero _
  | m + 1, n + 1 =>
    rw [ha] at hf
    rw [hb] at hg
    exact (hf.mul hg).mono (by omega)

/-- Excesses add in a product. -/
theorem HasExcess.mul (hF : HasExcess d F) (hG : HasExcess e G) : HasExcess (d + e) (F * G) := by
  intro j
  rw [show (fun v => coeff j ((F * G) v)) = ∑ p ∈ antidiagonal j,
    (fun v => coeff p.1 (F v)) * fun v => coeff p.2 (G v) from funext fun v => by
      simp [coeff_mul]]
  refine DegreeLT.finsetSum _ fun p hp => ?_
  rw [← mem_antidiagonal.1 hp]
  exact (hF p.1).mul_excess (hG p.2)

theorem hasExcess_const (c : ℚ⟦X⟧) : HasExcess 0 fun _ : V => c := fun j =>
  (degreeLT_one_const (coeff j c)).mono (by omega)

theorem HasExcess.finsetProd {ι : Type*} (t : Finset ι) {d : ι → ℤ} {F : ι → V → ℚ⟦X⟧}
    (hF : ∀ i ∈ t, HasExcess (d i) (F i)) : HasExcess (∑ i ∈ t, d i) (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact hasExcess_const 1
  | insert a t ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (hF a (mem_insert_self a t)).mul (ih fun i hi => hF i (mem_insert_of_mem hi))

theorem HasExcess.comp (hF : HasExcess d F) {φ L : W → V}
    (hφ : ∀ w s, φ (w + s) = φ w + L s) : HasExcess d (F ∘ φ) :=
  fun j => (hF j).comp (φ := φ) hφ

/-- A translation changes a family by one of one more excess. -/
theorem HasExcess.sub_translate (hF : HasExcess d F) (t : V) :
    HasExcess (d + 1) ((fun v => F (v + t)) - F) := fun j => by
  rw [show (fun v => coeff j (((fun v => F (v + t)) - F) v)) =
    (fun v => coeff j (F (v + t))) - fun v => coeff j (F v) from
      funext fun v => map_sub (coeff j) _ _]
  exact ((hF j).sub_translate t).mono (by omega)

/-- The exponential of `h` times a quadratic function has excess zero, times a linear one, less
its value at zero, excess one. -/
theorem hasExcess_rescale_exp {f : V → ℚ} (hf : DegreeLT 3 f) :
    HasExcess 0 fun v => rescale (f v) (exp ℚ) := fun j => by
  rw [show (fun v => coeff j (rescale (f v) (exp ℚ))) = (j.factorial : ℚ)⁻¹ • f ^ j from
    funext fun v => by simp [coeff_rescale, coeff_exp, mul_comm]]
  exact ((hf.pow j).const_mul _).mono (by omega)

theorem hasExcess_rescale_exp_sub {f g : V → ℚ} (hf : DegreeLT 2 f) (hg : DegreeLT 2 g) :
    HasExcess 1 fun v => rescale (f v) (exp ℚ) - rescale (g v) (exp ℚ) := fun j => by
  rw [show (fun v => coeff j (rescale (f v) (exp ℚ) - rescale (g v) (exp ℚ))) =
    (j.factorial : ℚ)⁻¹ • (f ^ j - g ^ j) from
    funext fun v => by simp [coeff_rescale, coeff_exp]; ring]
  obtain rfl | hj := j.eq_zero_or_pos
  · simpa using degreeLT_zero (V := V) _
  · exact (((hf.pow j).sub (hg.pow j)).const_mul _).mono (by omega)

/-- A factor `h ^ k` costs two units of excess for each power. -/
theorem HasExcess.of_X_pow_mul {k : ℕ} (hF : HasExcess d fun v => X ^ k * F v) :
    HasExcess (d - 2 * k) F := fun j => by
  have := hF (j + k)
  simp only [coeff_X_pow_mul] at this
  exact this.mono (by omega)

end Canon.Perturbative

end
