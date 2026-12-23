/-
Tests of the trace of the Jones–Wenzl projections.
-/
import Canon.Published2.TemperleyLieb.JonesWenzlTrace
import Canon.Lemmas.LambdaLattice.TemperleyLieb
import Canon.Lemmas.TemperleyLieb.GramPositive

/-!
# Tests of the trace of the Jones–Wenzl projections

The number is the Markov trace of the Jones–Wenzl element of the Temperley–Lieb algebra, and the
trace of a projection of every λ-lattice of modulus at least two.  Some values are computed.
-/

namespace Published2.TemperleyLieb.JonesWenzlTraceSanity

open Polynomial.Chebyshev

/-- It is the Markov trace of the Jones–Wenzl element, divided by the trace of the unit. -/
theorem eq_markovTrace {K : Type} [Field K] {δ : K} {n : ℕ}
    (h : ∀ j : ℕ, j < n → (S K j).eval δ ≠ 0) :
    jonesWenzlTrace δ n = TemperleyLiebB.markovTrace K δ n (TemperleyLiebB.jonesWenzl K δ n) /
      TemperleyLiebB.markovTrace K δ n 1 := by
  rw [TemperleyLiebB.markovTrace_jonesWenzl n fun j hj => (h j hj).isUnit,
    TemperleyLiebB.markovTrace_one, jonesWenzlTrace]

/-- In a λ-lattice of modulus `d ≥ 2` it is the trace of a projection of `A 0 n` that is orthogonal
to the Jones projections `e 1, …, e (n - 1)`. -/
theorem exists_tr_eq {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (hd : 2 ≤ L.modulus) (n : ℕ) :
    ∃ f ∈ L.alg 0 n, IsStarProjection f ∧ (∀ j, 1 ≤ j → j + 1 ≤ n → f * L.e j = 0) ∧
      L.tr f = (jonesWenzlTrace L.modulus n : ℝ) := by
  set d := L.modulus
  have hd0 : d ≠ 0 := by linarith
  have hS : ∀ m : ℕ, (S ℝ m).eval d ≠ 0 := fun m => (TemperleyLiebB.eval_S_pos_of_two_le hd m).ne'
  -- the recursion of Wenzl, with the expectation of each projection
  have key : ∀ m : ℕ, ∃ f g : 𝔄, f ∈ L.alg 0 (m + 1) ∧ IsStarProjection f ∧
      (∀ j, 1 ≤ j → j + 1 ≤ m + 1 → f * L.e j = 0) ∧
      L.cond 0 m f = (((S ℝ (m + 1 : ℕ)).eval d / (d * (S ℝ m).eval d) : ℝ) : ℂ) • g ∧ f * g = f ∧
      L.tr f = (jonesWenzlTrace d (m + 1) : ℝ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, 1, one_mem _, .one _, fun j hj hj' => by omega, ?_, one_mul 1, ?_⟩
      · simp [L.cond_one, hd0]
      · simp [L.tr_one, jonesWenzlTrace, hd0]
    | succ m ih =>
      obtain ⟨f, g, hf, hfp, hfe, hcond, hfg, htr⟩ := ih
      have hc : (S ℝ (m + 1 : ℕ)).eval d / (d * (S ℝ m).eval d) ≠ 0 :=
        div_ne_zero (hS _) (mul_ne_zero hd0 (hS m))
      obtain ⟨h1, h2, h3, h4, h5⟩ := L.jonesWenzl_step (m := m + 1) (by omega) hc hf hfp hfe hcond hfg
      have hrec : (S ℝ (m + 1 + 1 : ℕ)).eval d =
          d * (S ℝ (m + 1 : ℕ)).eval d - (S ℝ m).eval d := by
        have := S_add_two ℝ m
        push_cast
        rw [add_assoc, one_add_one_eq_two, this]
        simp
      have hc' : 1 - (d ^ 2 * ((S ℝ (m + 1 : ℕ)).eval d / (d * (S ℝ m).eval d)))⁻¹ =
          (S ℝ (m + 1 + 1 : ℕ)).eval d / (d * (S ℝ (m + 1 : ℕ)).eval d) := by
        have := hS m
        have := hS (m + 1)
        rw [hrec]
        field_simp
      rw [hc'] at h4
      refine ⟨_, f, h1, h2, h3, h4, h5, ?_⟩
      rw [← L.tr_cond 0 (m + 1), h4, map_smul, htr, smul_eq_mul, ← Complex.ofReal_mul]
      congr 1
      have := hS (m + 1)
      rw [jonesWenzlTrace, jonesWenzlTrace]
      field_simp
      ring
  cases n with
  | zero => exact ⟨1, one_mem _, .one _, fun j hj hj' => by omega, by
      simp [L.tr_one, jonesWenzlTrace]⟩
  | succ m =>
    obtain ⟨f, g, hf, hfp, hfe, -, -, htr⟩ := key m
    exact ⟨f, hf, hfp, hfe, htr⟩

/-- Values on at most three strands. -/
theorem values (δ : ℝ) (hδ : δ ≠ 0) : jonesWenzlTrace δ 0 = 1 ∧ jonesWenzlTrace δ 1 = 1 ∧
    jonesWenzlTrace δ 2 = 1 - (δ ^ 2)⁻¹ ∧ jonesWenzlTrace δ 3 = 1 - 2 * (δ ^ 2)⁻¹ := by
  have h3 : S ℝ 3 = Polynomial.X * (Polynomial.X ^ 2 - 1) - Polynomial.X := by
    have := S_add_two ℝ 1
    norm_num [S_two] at this
    exact this
  simp only [jonesWenzlTrace]
  refine ⟨by simp, by simp [hδ], ?_, ?_⟩
  · simp [S_two, field]
  · push_cast
    rw [h3]
    simp
    field_simp
    ring

/-- At index `4` the projection on `n` strands has trace `(n + 1) / 2 ^ n`. -/
theorem jonesWenzlTrace_two (n : ℕ) : jonesWenzlTrace (2 : ℝ) n = (n + 1) / 2 ^ n := by
  simp [jonesWenzlTrace, S_eval_two]

/-- At index `2` the projection on three strands has trace zero, which is why the third Jones–Wenzl
projection vanishes in a subfactor of index `2`. -/
theorem jonesWenzlTrace_sqrt_two : jonesWenzlTrace √2 3 = 0 := by
  rw [(values √2 (by positivity)).2.2.2]
  norm_num

end Published2.TemperleyLieb.JonesWenzlTraceSanity
