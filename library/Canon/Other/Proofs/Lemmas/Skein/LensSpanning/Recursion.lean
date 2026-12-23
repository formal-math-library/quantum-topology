import Canon.Other.Proofs.Lemmas.Skein.Torus.ProductToSum

/-!
# The reduction of Hoste and Przytycki for lens spaces

Let `T` be a threaded family of elements of an algebra satisfying the product-to-sum formula, and
let `f` be a linear map on the algebra which reduces the meridian `(0, 1)` and the curve `(1, 1)`
when they stand on the left, and the primitive vector `μ` and the vectors `l + k • μ` when they
stand on the right. This is what a lens space does to skeins in a thickened Heegaard torus. Then
every value of `f` at a `T v`, and at a power of `T (1, 0)`, is a combination of the values at the
powers of `T (1, 0)` up to half of the first coordinate of `μ`.
-/

open Polynomial

namespace Canon.ProductToSum

variable {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S] {N : Type*} [AddCommGroup N]
  [Module R N] {A : Rˣ} {T : ℤ × ℤ → S} {f : S →ₗ[R] N}

/-- A threaded family obeys the product rule along a line through the origin. -/
lemma mul_smul_eq_add (hT : IsThreaded R T) {x : ℤ × ℤ} (hx : IsCoprime x.1 x.2) (m n : ℤ) :
    T (m • x) * T (n • x) = T ((m + n) • x) + T ((m - n) • x) := by
  rw [hT m x hx, hT n x hx, hT (m + n) x hx, hT (m - n) x hx, ← map_mul, ← map_add,
    Polynomial.Chebyshev.C_mul_C]

/-- An expression for the last term of a product, the other two terms being given. -/
lemma eq_smul_sub_of_eq {u : Rˣ} {x y z : S} {r : R} (h : x = (u : R) • y + r • z) :
    y = ((u⁻¹ : Rˣ) : R) • (x - r • z) := by
  rw [h, add_sub_cancel_right, smul_smul, Units.inv_mul, one_smul]

/-- The span of `f (T (1, 0) ^ i * y)` for `i ≤ n`. -/
def powerSpan (f : S →ₗ[R] N) (T : ℤ × ℤ → S) (n : ℕ) (y : S) : Submodule R N :=
  Submodule.span R ((fun i : ℕ => f (T (1, 0) ^ i * y)) '' Set.Iic n)

/-- The power spans grow with the exponent. -/
lemma powerSpan_mono {m n : ℕ} (h : m ≤ n) (y : S) : powerSpan f T m y ≤ powerSpan f T n y :=
  Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 h))

/-- A power in the allowed range lies in the power span. -/
lemma mem_powerSpan {i n : ℕ} (h : i ≤ n) (y : S) : f (T (1, 0) ^ i * y) ∈ powerSpan f T n y :=
  Submodule.subset_span ⟨i, h, rfl⟩

/-- Shifting the argument by `T (1, 0)` raises the exponent by one. -/
lemma powerSpan_mul_le (n : ℕ) (y : S) :
    powerSpan f T n (T (1, 0) * y) ≤ powerSpan f T (n + 1) y := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  show f _ ∈ powerSpan f T (n + 1) y
  rw [← mul_assoc, ← pow_succ]
  exact mem_powerSpan (Nat.succ_le_succ hi) y

/-- A two-sided induction from the values at `0` and `1`. -/
lemma int_two_step {P : ℤ → Prop} (h0 : P 0) (h1 : P 1)
    (up : ∀ s, P (s - 1) → P s → P (s + 1)) (down : ∀ s, P s → P (s + 1) → P (s - 1)) (s : ℤ) :
    P s := by
  suffices h : P s ∧ P (s + 1) from h.1
  induction s using Int.induction_on with
  | zero => exact ⟨h0, by simpa using h1⟩
  | succ n ih => exact ⟨ih.2, by simpa [add_assoc] using up (n + 1) (by simpa using ih.1) ih.2⟩
  | pred n ih => exact ⟨down (-n) ih.1 ih.2, by simpa using ih.1⟩

/-- With the meridian reduced on the left, `T (0, s)` acts on the left as a scalar. -/
lemma apply_vertical_mem (hT : IsThreaded R T) {δ : R}
    (hm : ∀ y, f (T (0, 1) * y) = δ • f y) (s : ℤ) (y : S) :
    f (T (0, s) * y) ∈ powerSpan f T 0 y := by
  have hy : f y ∈ powerSpan f T 0 y := by simpa using mem_powerSpan (le_refl 0) (T := T) y
  have hrec : ∀ r : ℤ, f (T (0, r + 1) * y) + f (T (0, r - 1) * y) = δ • f (T (0, r) * y) := by
    intro r
    have h := mul_smul_eq_add hT (x := (0, 1)) isCoprime_one_right 1 r
    rw [one_smul] at h
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h
    rw [← hm, ← mul_assoc, h, ← map_add, add_mul]
    have e : T (0, 1 - r) = T (0, r - 1) := by
      rw [show ((0, 1 - r) : ℤ × ℤ) = -(0, r - 1) by simp]
      exact apply_neg hT _
    rw [e, add_comm 1 r]
  induction s using int_two_step with
  | h0 =>
    rw [show ((0, (0 : ℤ)) : ℤ × ℤ) = 0 from rfl, apply_zero hT, two_mul, map_add]
    exact add_mem hy hy
  | h1 => rw [hm]; exact Submodule.smul_mem _ _ hy
  | up r h h' =>
    rw [eq_sub_of_add_eq (hrec r)]
    exact sub_mem (Submodule.smul_mem _ _ h') h
  | down r h h' =>
    rw [eq_sub_of_add_eq' (hrec r)]
    exact sub_mem (Submodule.smul_mem _ _ h) h'

/-- With the meridian and the diagonal reduced on the left, `T (1, s)` acts on the left as
`T (1, 0)` does, up to scalars. -/
lemma apply_one_mem (hT : IsThreaded R T) (hH : ∀ v w, Holds A T v w) {δ c : R}
    (hm : ∀ y, f (T (0, 1) * y) = δ • f y)
    (hd : ∀ y, f (T (1, 1) * y) = c • f (T (1, 0) * y)) (s : ℤ) (y : S) :
    f (T (1, s) * y) ∈ powerSpan f T 1 y := by
  have hy : f (T (1, 0) * y) ∈ powerSpan f T 1 y := by
    simpa using mem_powerSpan (le_refl 1) (T := T) y
  have hrec : ∀ r : ℤ, T (0, 1) * T (1, r) * y =
      ((A ^ (-1 : ℤ) : Rˣ) : R) • (T (1, r + 1) * y) +
        ((A ^ (1 : ℤ) : Rˣ) : R) • (T (1, r - 1) * y) := by
    intro r
    have h := hH (0, 1) (1, r)
    rw [Holds, show det (0, 1) (1, r) = -1 by simp [det],
      show ((0, 1) : ℤ × ℤ) + (1, r) = (1, r + 1) by simp [add_comm],
      show ((0, 1) : ℤ × ℤ) - (1, r) = -(1, r - 1) by simp, apply_neg hT] at h
    simp only [neg_neg] at h
    rw [h, add_mul, smul_mul_assoc, smul_mul_assoc]
  induction s using int_two_step with
  | h0 => exact hy
  | h1 => rw [hd]; exact Submodule.smul_mem _ _ hy
  | up r h h' =>
    rw [eq_smul_sub_of_eq (hrec r), map_smul, map_sub, map_smul, mul_assoc, hm]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ h') (Submodule.smul_mem _ _ h))
  | down r h h' =>
    rw [eq_smul_sub_of_eq ((hrec r).trans (add_comm _ _)), map_smul, map_sub, map_smul, mul_assoc,
      hm]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ h'))

/-- On the left, `T v` acts through the powers of `T (1, 0)` up to `|v.1|`: the polynomial of
degree `|v.1|` in the core of the solid torus. -/
lemma apply_mem_powerSpan (hT : IsThreaded R T) (hH : ∀ v w, Holds A T v w) {δ c : R}
    (hm : ∀ y, f (T (0, 1) * y) = δ • f y)
    (hd : ∀ y, f (T (1, 1) * y) = c • f (T (1, 0) * y)) (v : ℤ × ℤ) (y : S) :
    f (T v * y) ∈ powerSpan f T v.1.natAbs y := by
  suffices h : ∀ (n : ℕ) (s : ℤ) (y : S), f (T ((n : ℤ), s) * y) ∈ powerSpan f T n y by
    rcases Int.natAbs_eq v.1 with e | e
    · simpa [← e] using h v.1.natAbs v.2 y
    · rw [← apply_neg hT v, show -v = ((v.1.natAbs : ℤ), -v.2) from
        Prod.ext (show -v.1 = (v.1.natAbs : ℤ) by omega) rfl]
      exact h _ _ _
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact fun s y => by simpa using apply_vertical_mem hT hm s y
  | one => exact fun s y => by simpa using apply_one_mem hT hH hm hd s y
  | more n h h' =>
    intro s y
    have e := hH (((n + 1 : ℕ) : ℤ), s) (1, 0)
    rw [Holds, show det (((n + 1 : ℕ) : ℤ), s) (1, 0) = -s by simp [det],
      show (((n + 1 : ℕ) : ℤ), s) + ((1, 0) : ℤ × ℤ) = (((n + 1 + 1 : ℕ) : ℤ), s) by simp,
      show (((n + 1 : ℕ) : ℤ), s) - ((1, 0) : ℤ × ℤ) = ((n : ℤ), s) by simp] at e
    rw [eq_smul_sub_of_eq e, smul_mul_assoc, map_smul, sub_mul, map_sub, smul_mul_assoc, map_smul,
      mul_assoc]
    exact Submodule.smul_mem _ _ (sub_mem (powerSpan_mul_le _ _ (h' s _))
      (Submodule.smul_mem _ _ (powerSpan_mono (by omega) y (h s y))))

/-- An integer within half of `p` in the class of `x` modulo `p`. -/
lemma exists_natAbs_add_mul_le (x : ℤ) {p : ℕ} (hp : 0 < p) :
    ∃ k : ℤ, (x + k * p).natAbs ≤ p / 2 := by
  refine ⟨-((x + (p / 2 : ℕ)) / p), ?_⟩
  have h := Int.emod_add_mul_ediv (x + (p / 2 : ℕ)) p
  have h₁ := Int.emod_nonneg (x + (p / 2 : ℕ)) (b := (p : ℤ)) (by omega)
  have h₂ := Int.emod_lt_of_pos (x + (p / 2 : ℕ)) (b := (p : ℤ)) (by omega)
  have e : x + -((x + (p / 2 : ℕ)) / p) * p = (x + (p / 2 : ℕ)) % p - (p / 2 : ℕ) := by
    linarith [mul_comm ((p : ℤ)) ((x + (p / 2 : ℕ)) / p)]
  rw [e]
  omega

/-- The spanning argument of Frohman and Gelca: the values of `f` at `T (x • l + k • μ)` are
combinations of the values at the first powers of `T (1, 0)`, by induction on `x`. -/
lemma apply_lattice_mem (hT : IsThreaded R T) (hH : ∀ v w, Holds A T v w) {δ δ' c : R}
    (hm : ∀ y, f (T (0, 1) * y) = δ • f y)
    (hd : ∀ y, f (T (1, 1) * y) = c • f (T (1, 0) * y)) {l μ : ℤ × ℤ}
    (hμc : IsCoprime μ.1 μ.2) {p : ℕ} (hp : 0 < p) (hμp : μ.1 = p)
    (hμ : ∀ y, f (y * T μ) = δ' • f y)
    (hl : ∀ k k' : ℤ, ∃ r : R, ∀ y, f (y * T (l + k • μ)) = r • f (y * T (l + k' • μ)))
    (x : ℕ) (k : ℤ) : f (T ((x : ℤ) • l + k • μ)) ∈ powerSpan f T (p / 2) 1 := by
  have low : ∀ v : ℤ × ℤ, v.1.natAbs ≤ p / 2 → f (T v) ∈ powerSpan f T (p / 2) 1 := fun v hv =>
    powerSpan_mono hv _ (by simpa using apply_mem_powerSpan hT hH hm hd v 1)
  choose κ hκ using fun j : ℤ => exists_natAbs_add_mul_le (j * l.1) hp
  have base : ∀ j : ℤ, f (T (j • l + κ j • μ)) ∈ powerSpan f T (p / 2) 1 := fun j =>
    low _ (by simpa [hμp] using hκ j)
  induction x using Nat.twoStepInduction generalizing k with
  | zero =>
    rw [Nat.cast_zero, zero_smul, zero_add]
    have hrec : ∀ r : ℤ, f (T ((r + 1) • μ)) + f (T ((r - 1) • μ)) = δ' • f (T (r • μ)) := by
      intro r
      rw [← map_add, ← mul_smul_eq_add hT hμc r 1, one_smul, hμ]
    have h1 : f 1 ∈ powerSpan f T (p / 2) 1 := by
      simpa using mem_powerSpan (Nat.zero_le _) (T := T) (f := f) (1 : S)
    induction k using int_two_step with
    | h0 =>
      rw [zero_smul, apply_zero hT, show (2 : S) = 1 + 1 from one_add_one_eq_two.symm, map_add]
      exact add_mem h1 h1
    | h1 =>
      rw [one_smul, show f (T μ) = δ' • f 1 by rw [← hμ 1, one_mul]]
      exact Submodule.smul_mem _ _ h1
    | up r h h' =>
      rw [eq_sub_of_add_eq (hrec r)]
      exact sub_mem (Submodule.smul_mem _ _ h') h
    | down r h h' =>
      rw [eq_sub_of_add_eq' (hrec r)]
      exact sub_mem (Submodule.smul_mem _ _ h) h'
  | one =>
    rw [Nat.cast_one, one_smul]
    obtain ⟨r, hr⟩ := hl k (κ 1)
    have e := hr 1
    rw [one_mul, one_mul] at e
    rw [e]
    exact Submodule.smul_mem _ _ (by simpa using base 1)
  | more x h h' =>
    set j : ℤ := ((x + 2 : ℕ) : ℤ) with hj
    set w : ℤ × ℤ := ((x + 1 : ℕ) : ℤ) • l + κ j • μ with hw
    have e₁ := hH w (l + (k - κ j) • μ)
    rw [Holds, show w + (l + (k - κ j) • μ) = j • l + k • μ by rw [hw, hj]; push_cast; module,
      show w - (l + (k - κ j) • μ) = (x : ℤ) • l + (2 * κ j - k) • μ by
        rw [hw]; push_cast; module] at e₁
    have e₂ := hH w (l + (0 : ℤ) • μ)
    rw [Holds, show w + (l + (0 : ℤ) • μ) = j • l + κ j • μ by rw [hw, hj]; push_cast; module,
      show w - (l + (0 : ℤ) • μ) = (x : ℤ) • l + κ j • μ by rw [hw]; push_cast; module] at e₂
    obtain ⟨r, hr⟩ := hl (k - κ j) 0
    rw [eq_smul_sub_of_eq e₁, map_smul, map_sub, map_smul, hr, e₂, map_add, map_smul, map_smul]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (add_mem
      (Submodule.smul_mem _ _ (base j)) (Submodule.smul_mem _ _ (h (κ j)))))
      (Submodule.smul_mem _ _ (h _)))

/-- With `l`, `μ` a basis of the lattice, all powers of `T (1, 0)` reduce to those up to half of
the first coordinate of `μ`. -/
theorem apply_pow_mem (hT : IsThreaded R T) (hH : ∀ v w, Holds A T v w) {δ δ' c : R}
    (hm : ∀ y, f (T (0, 1) * y) = δ • f y)
    (hd : ∀ y, f (T (1, 1) * y) = c • f (T (1, 0) * y)) {l μ : ℤ × ℤ} (hdet : det l μ = -1)
    {p : ℕ} (hp : 0 < p) (hμp : μ.1 = p) (hμ : ∀ y, f (y * T μ) = δ' • f y)
    (hl : ∀ k k' : ℤ, ∃ r : R, ∀ y, f (y * T (l + k • μ)) = r • f (y * T (l + k' • μ))) (n : ℕ) :
    f (T (1, 0) ^ n) ∈ powerSpan f T (p / 2) 1 := by
  simp only [det] at hdet
  have hμc : IsCoprime μ.1 μ.2 := ⟨l.2, -l.1, by linear_combination -hdet⟩
  have all : ∀ v, f (T v) ∈ powerSpan f T (p / 2) 1 := by
    intro v
    obtain ⟨x, k, rfl⟩ : ∃ x k : ℤ, v = x • l + k • μ :=
      ⟨-(v.1 * μ.2 - v.2 * μ.1), -(l.1 * v.2 - l.2 * v.1), Prod.ext
        (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination v.1 * hdet)
        (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination v.2 * hdet)⟩
    rcases Int.natAbs_eq x with e | e
    · rw [e]; exact apply_lattice_mem hT hH hm hd hμc hp hμp hμ hl _ k
    · rw [← apply_neg hT, show -(x • l + k • μ) = (x.natAbs : ℤ) • l + (-k) • μ by
        rw [show (x.natAbs : ℤ) = -x by omega]; module]
      exact apply_lattice_mem hT hH hm hd hμc hp hμp hμ hl _ _
  have step : ∀ (i : ℕ) (j : ℤ), f (T (j, 0) * T (1, 0) ^ i) ∈ powerSpan f T (p / 2) 1 := by
    intro i
    induction i with
    | zero => intro j; simpa using all (j, 0)
    | succ i ih =>
      intro j
      have e := mul_smul_eq_add hT (x := (1, 0)) isCoprime_one_left j 1
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at e
      rw [pow_succ', ← mul_assoc, e, add_mul, map_add]
      exact add_mem (ih _) (ih _)
  rcases n with _ | n
  · simpa using mem_powerSpan (Nat.zero_le _) (T := T) (f := f) (1 : S)
  · rw [pow_succ']
    exact step n 1

/-- If the threaded family spans and the map is onto, the first powers of `T (1, 0)` span the
target. -/
theorem span_range_powers_eq_top (hT : IsThreaded R T) (hH : ∀ v w, Holds A T v w)
    (hspan : Submodule.span R (insert (1 : S) (Set.range T)) = ⊤) (hf : Function.Surjective f)
    {δ δ' c : R} (hm : ∀ y, f (T (0, 1) * y) = δ • f y)
    (hd : ∀ y, f (T (1, 1) * y) = c • f (T (1, 0) * y)) {l μ : ℤ × ℤ} (hdet : det l μ = -1)
    {p : ℕ} (hp : 0 < p) (hμp : μ.1 = p) (hμ : ∀ y, f (y * T μ) = δ' • f y)
    (hl : ∀ k k' : ℤ, ∃ r : R, ∀ y, f (y * T (l + k • μ)) = r • f (y * T (l + k' • μ))) :
    Submodule.span R (Set.range fun i : Fin (p / 2 + 1) => f (T (1, 0) ^ (i : ℕ))) = ⊤ := by
  set V := Submodule.span R (Set.range fun i : Fin (p / 2 + 1) => f (T (1, 0) ^ (i : ℕ)))
  have hpow : ∀ n : ℕ, f (T (1, 0) ^ n) ∈ V := fun n => by
    refine Submodule.span_le.2 ?_ (apply_pow_mem hT hH hm hd hdet hp hμp hμ hl n)
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨⟨i, Nat.lt_succ_of_le hi⟩, by simp⟩
  refine eq_top_iff.2 fun y hy => ?_
  clear hy
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ Submodule.span R (insert (1 : S) (Set.range T)) := hspan ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨v, rfl⟩
    · simpa using hpow 0
    · have h := apply_mem_powerSpan hT hH hm hd v 1
      rw [mul_one] at h
      refine Submodule.span_le.2 ?_ h
      rintro _ ⟨i, -, rfl⟩
      simpa using hpow i
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact V.smul_mem r ha

end Canon.ProductToSum
