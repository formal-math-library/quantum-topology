import Canon.Published2.Paragroup.FourGraphs.Sanity
import Canon.Published2.Paragroup.TemperleyLieb
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Tests for the Temperley–Lieb connection of a graph

The blocks of the connection are scalar matrices plus multiples of a projection of rank one. So it
is biunitary exactly when the parameter fits the eigenvalue of the weights.
-/

namespace Published2.Paragroup.TemperleyLiebSanity

open scoped ComplexConjugate Matrix

variable {V : Type} {G : BipartiteMultigraph V} {μ : V → ℝ} {hμ : ∀ v, 0 < μ v} {ε : Circle}

/-! ### The four graphs -/

/-- The weights of the square satisfy the Perron–Frobenius condition exactly when those of the graph
do. -/
theorem isPerronFrobenius_constantSquare [Fintype V] {β : ℝ} :
    (constantSquare G μ hμ).IsPerronFrobenius β β ↔ G.IsPerronFrobenius β μ := by
  refine ⟨fun h => h.upper, fun h => ⟨h, h, fun v => ?_, fun w => ?_⟩⟩
  · refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (h.2.2 v)
    exact congrArg (fun n : ℕ => (n * μ w : ℝ)) (Fintype.card_fin _)
  · refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (h.2.2 w)
    exact congrArg (fun n : ℕ => (n * μ v : ℝ)) ((Fintype.card_fin _).trans (G.adj_comm v w))

/-! ### The blocks -/

open Classical in
/-- The vector on the paths of length two from `a` to `d` that is carried by the paths which go
along an edge and back, with the square roots of the weights of their middle vertices. -/
noncomputable def cup (G : BipartiteMultigraph V) (μ : V → ℝ) (a d : V)
    (x : Σ b, Fin (G.adj a b) × Fin (G.adj b d)) : ℂ :=
  if (⟨x.1, d, x.2.2⟩ : G.Dart) = (⟨a, x.1, x.2.1⟩ : G.Dart).rev then (√(μ x.1 / μ a) : ℝ) else 0

theorem star_cup (a d : V) : star (cup G μ a d) = cup G μ a d := by
  ext x
  rw [Pi.star_apply, cup]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

/-- Two paths of length two are equal when their two steps are. -/
theorem path_eq_iff {a d : V} {x y : Σ b, Fin (G.adj a b) × Fin (G.adj b d)} :
    ((⟨a, x.1, x.2.1⟩ : G.Dart) = ⟨a, y.1, y.2.1⟩ ∧ (⟨x.1, d, x.2.2⟩ : G.Dart) = ⟨y.1, d, y.2.2⟩) ↔
      x = y := by
  constructor
  · obtain ⟨b, k, n⟩ := x
    obtain ⟨c, m, l⟩ := y
    dsimp only
    rintro ⟨h, h'⟩
    obtain rfl : b = c := congrArg BipartiteMultigraph.Dart.dst h
    simp only [BipartiteMultigraph.Dart.mk.injEq, heq_eq_eq, true_and] at h h'
    rw [h, h']
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- The blocks of the connection: a scalar matrix and a multiple of a matrix of rank at most one. -/
theorem block_eq [DecidableEq V] (a d : V) : (temperleyLiebConnection G μ hμ ε).block a d =
    (ε : ℂ) • (1 : Matrix (Σ b, Fin (G.adj a b) × Fin (G.adj b d))
      (Σ b, Fin (G.adj a b) × Fin (G.adj b d)) ℂ) +
      (ε : ℂ)⁻¹ • Matrix.vecMulVec (cup G μ a d) (cup G μ a d) := by
  classical
  have key : ∀ x y : Σ b, Fin (G.adj a b) × Fin (G.adj b d),
      (if (⟨a, x.1, x.2.1⟩ : G.Dart) = ⟨a, y.1, y.2.1⟩ ∧
        (⟨x.1, d, x.2.2⟩ : G.Dart) = ⟨y.1, d, y.2.2⟩ then (ε : ℂ) else 0) +
      (if (⟨x.1, d, x.2.2⟩ : G.Dart) = (⟨a, x.1, x.2.1⟩ : G.Dart).rev ∧
        (⟨y.1, d, y.2.2⟩ : G.Dart) = (⟨a, y.1, y.2.1⟩ : G.Dart).rev
        then (ε : ℂ)⁻¹ * (√(μ y.1 * μ x.1 / (μ a * μ d)) : ℝ) else 0) =
      (ε : ℂ) * (1 : Matrix _ _ ℂ) x y + (ε : ℂ)⁻¹ * (cup G μ a d x * cup G μ a d y) := by
    intro x y
    rw [Matrix.one_apply, if_congr path_eq_iff rfl rfl, cup, cup]
    congr 1
    · split_ifs <;> simp
    · by_cases h1 : (⟨x.1, d, x.2.2⟩ : G.Dart) = (⟨a, x.1, x.2.1⟩ : G.Dart).rev
      · by_cases h2 : (⟨y.1, d, y.2.2⟩ : G.Dart) = (⟨a, y.1, y.2.1⟩ : G.Dart).rev
        · have hd : μ d = μ a := congrArg (fun e => μ e.dst) h1
          rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, ← Complex.ofReal_mul, ← Real.sqrt_mul
            (div_pos (hμ _) (hμ _)).le, hd, mul_comm (μ y.1), mul_div_mul_comm]
        · simp [h2]
      · simp [h1]
  exact Matrix.ext key

/-- The length of the vector of the paths that go along an edge and back. -/
theorem cup_dotProduct_cup [Fintype V] {β : ℝ} (h : G.IsPerronFrobenius β μ) (a : V) :
    cup G μ a a ⬝ᵥ cup G μ a a = β := by
  have ha := (h.2.1 a).ne'
  have key : ∀ b, ∑ x : Fin (G.adj a b) × Fin (G.adj b a), cup G μ a a ⟨b, x⟩ * cup G μ a a ⟨b, x⟩ =
      ((G.adj a b * μ b / μ a : ℝ) : ℂ) := by
    intro b
    have hb : ∀ k : Fin (G.adj a b), ∑ n : Fin (G.adj b a), cup G μ a a ⟨b, k, n⟩ *
        cup G μ a a ⟨b, k, n⟩ = ((μ b / μ a : ℝ) : ℂ) := by
      intro k
      rw [Finset.sum_eq_single (k.cast (G.adj_comm a b))]
      · have hk : cup G μ a a ⟨b, k, k.cast (G.adj_comm a b)⟩ = (√(μ b / μ a) : ℝ) := if_pos rfl
        rw [hk, ← Complex.ofReal_mul, Real.mul_self_sqrt (div_pos (h.2.1 b) (h.2.1 a)).le]
      · intro n _ hn
        rw [cup, if_neg, zero_mul]
        rintro e
        exact hn (eq_of_heq (BipartiteMultigraph.Dart.mk.inj e).2.2)
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ => hb k, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [dotProduct, Fintype.sum_sigma, Finset.sum_congr rfl fun b _ => key b, ← Complex.ofReal_sum,
    ← Finset.sum_div, h.2.2, mul_div_cancel_right₀ _ ha]

/-- No path between different vertices goes along an edge and back. -/
theorem cup_eq_zero {a d : V} (h : a ≠ d) : cup G μ a d = 0 := by
  ext x
  rw [cup, if_neg, Pi.zero_apply]
  exact fun e => h (congrArg BipartiteMultigraph.Dart.dst e).symm

/-! ### Biunitarity -/

/-- The product of a scalar matrix plus a multiple of a matrix of rank one with its adjoint. -/
theorem mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (hv : star v = v) :
    ((ε : ℂ) • (1 : Matrix ι ι ℂ) + (ε : ℂ)⁻¹ • Matrix.vecMulVec v v) *
      ((ε : ℂ) • (1 : Matrix ι ι ℂ) + (ε : ℂ)⁻¹ • Matrix.vecMulVec v v)ᴴ =
      1 + ((ε : ℂ) ^ 2 + (ε : ℂ)⁻¹ ^ 2 + v ⬝ᵥ v) • Matrix.vecMulVec v v := by
  have hε : (ε : ℂ) * (ε : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ε.coe_ne_zero
  have hc : star (ε : ℂ) = (ε : ℂ)⁻¹ := (Circle.coe_inv_eq_conj ε).symm
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_vecMulVec, hv, star_inv₀, hc, inv_inv, add_mul,
    mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, one_mul, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul, hε,
    mul_comm (ε : ℂ)⁻¹ (ε : ℂ), hε, one_smul, one_smul, add_smul, add_smul, sq, sq]
  abel

theorem conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (hv : star v = v) :
    ((ε : ℂ) • (1 : Matrix ι ι ℂ) + (ε : ℂ)⁻¹ • Matrix.vecMulVec v v)ᴴ *
      ((ε : ℂ) • (1 : Matrix ι ι ℂ) + (ε : ℂ)⁻¹ • Matrix.vecMulVec v v) =
      1 + ((ε : ℂ) ^ 2 + (ε : ℂ)⁻¹ ^ 2 + v ⬝ᵥ v) • Matrix.vecMulVec v v := by
  rw [← mul_conjTranspose v hv]
  have hc : star (ε : ℂ) = (ε : ℂ)⁻¹ := (Circle.coe_inv_eq_conj ε).symm
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_vecMulVec, hv]
  have h1 (M : Matrix ι ι ℂ) (x : ℂ) : Commute (x • (1 : Matrix ι ι ℂ)) M :=
    (Commute.one_left M).smul_left x
  exact ((h1 _ _).add_left ((h1 _ _).symm.add_right
    (((Commute.refl _).smul_left _).smul_right _))).eq

/-- The coefficient by which a block fails to be unitary vanishes on the paths between different
vertices, and when the parameter fits the eigenvalue. -/
theorem smul_vecMulVec_cup [Fintype V] {β : ℝ} (h : G.IsPerronFrobenius β μ)
    (hβ : (ε : ℂ) ^ 2 + (ε : ℂ)⁻¹ ^ 2 = -β) (a d : V) :
    ((ε : ℂ) ^ 2 + (ε : ℂ)⁻¹ ^ 2 + cup G μ a d ⬝ᵥ cup G μ a d) •
      Matrix.vecMulVec (cup G μ a d) (cup G μ a d) = 0 := by
  by_cases had : a = d
  · subst had
    rw [cup_dotProduct_cup h, hβ, neg_add_cancel, zero_smul]
  · rw [cup_eq_zero had, Matrix.zero_vecMulVec, smul_zero]

theorem rev_injective {x y : G.Dart} : x.rev = y.rev ↔ x = y :=
  ⟨fun h => by rw [← x.rev_rev, h, y.rev_rev], congrArg _⟩

/-- The value of a mirrored cell. The two summands change places. -/
theorem renormalization {a b c d : V} (k : Fin (G.adj a b)) (m : Fin (G.adj a c))
    (n : Fin (G.adj b d)) (l : Fin (G.adj c d)) :
    temperleyLiebConnection G μ hμ ε (k.cast (G.adj_comm a b)) n m (l.cast (G.adj_comm c d)) =
      (√(μ a * μ d / (μ b * μ c)) : ℝ) * conj (temperleyLiebConnection G μ hμ ε k m n l) := by
  classical
  have h1 : ((⟨b, d, n⟩ : G.Dart) = (⟨a, b, k⟩ : G.Dart).rev ∧
      (⟨c, d, l⟩ : G.Dart).rev = ⟨a, c, m⟩) ↔ (⟨c, d, l⟩ : G.Dart) = (⟨a, c, m⟩ : G.Dart).rev ∧
        (⟨b, d, n⟩ : G.Dart) = (⟨a, b, k⟩ : G.Dart).rev := by
    rw [and_comm, ← rev_injective, BipartiteMultigraph.Dart.rev_rev]
  have h2 : ((⟨c, d, l⟩ : G.Dart).rev = (⟨b, d, n⟩ : G.Dart).rev ∧
      (⟨a, c, m⟩ : G.Dart) = (⟨a, b, k⟩ : G.Dart).rev.rev) ↔
        (⟨a, c, m⟩ : G.Dart) = ⟨a, b, k⟩ ∧ (⟨c, d, l⟩ : G.Dart) = ⟨b, d, n⟩ := by
    rw [and_comm, rev_injective, BipartiteMultigraph.Dart.rev_rev]
  have h3 : (√(μ a * μ d / (μ b * μ c)) : ℝ) * (√(μ b * μ c / (μ a * μ d)) : ℝ) = (1 : ℂ) := by
    have ha := hμ a
    have hb := hμ b
    have hc := hμ c
    have hd := hμ d
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ (by positivity),
      div_self (by positivity), Real.sqrt_one, Complex.ofReal_one]
  have hε : conj (ε : ℂ) = (ε : ℂ)⁻¹ := (Circle.coe_inv_eq_conj ε).symm
  have key : (if (⟨b, d, n⟩ : G.Dart) = (⟨a, b, k⟩ : G.Dart).rev ∧
        (⟨c, d, l⟩ : G.Dart).rev = ⟨a, c, m⟩ then (ε : ℂ) else 0) +
      (if (⟨c, d, l⟩ : G.Dart).rev = (⟨b, d, n⟩ : G.Dart).rev ∧
        (⟨a, c, m⟩ : G.Dart) = (⟨a, b, k⟩ : G.Dart).rev.rev
        then (ε : ℂ)⁻¹ * (√(μ a * μ d / (μ b * μ c)) : ℝ) else 0) =
      (√(μ a * μ d / (μ b * μ c)) : ℝ) * conj (
        (if (⟨a, c, m⟩ : G.Dart) = ⟨a, b, k⟩ ∧ (⟨c, d, l⟩ : G.Dart) = ⟨b, d, n⟩
          then (ε : ℂ) else 0) +
        if (⟨c, d, l⟩ : G.Dart) = (⟨a, c, m⟩ : G.Dart).rev ∧
          (⟨b, d, n⟩ : G.Dart) = (⟨a, b, k⟩ : G.Dart).rev
          then (ε : ℂ)⁻¹ * (√(μ b * μ c / (μ a * μ d)) : ℝ) else 0) := by
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl, map_add, mul_add, add_comm, apply_ite conj,
      apply_ite conj, map_mul, map_inv₀, hε, inv_inv, Complex.conj_ofReal, map_zero, mul_ite,
      mul_ite, mul_zero, mul_left_comm, h3, mul_one, mul_comm (ε : ℂ)⁻¹]
  exact key

/-- The Temperley–Lieb connection is biunitary exactly when the parameter fits the eigenvalue. -/
theorem isBiunitary_iff [Fintype V] [DecidableEq V] [Nonempty V] {β : ℝ}
    (h : G.IsPerronFrobenius β μ) : (temperleyLiebConnection G μ hμ ε).IsBiunitary ↔
      (ε : ℂ) ^ 2 + (ε : ℂ)⁻¹ ^ 2 = -β := by
  constructor
  · intro H
    obtain ⟨a⟩ := ‹Nonempty V›
    have h1 := H.block_mul_conjTranspose a a
    rw [block_eq] at h1
    have h2 := (mul_conjTranspose (ε := ε) _ (star_cup (G := G) (μ := μ) a a)).symm.trans h1
    have h3 : ((ε : ℂ) ^ 2 + (ε : ℂ)⁻¹ ^ 2 + cup G μ a a ⬝ᵥ cup G μ a a) •
        Matrix.vecMulVec (cup G μ a a) (cup G μ a a) = 0 := add_eq_left.1 h2
    rw [cup_dotProduct_cup h, smul_eq_zero] at h3
    refine eq_neg_of_add_eq_zero_left (h3.resolve_right fun h0 => ?_)
    have h4 := cup_dotProduct_cup h a
    rw [(Matrix.vecMulVec_eq_zero.1 h0).elim id id, zero_dotProduct] at h4
    exact h.1.ne (Complex.ofReal_injective h4)
  · intro hβ
    exact {
      block_mul_conjTranspose := fun a d => by
        rw [block_eq]
        refine (mul_conjTranspose _ (star_cup a d)).trans ?_
        rw [smul_vecMulVec_cup h hβ, add_zero]
        rfl
      conjTranspose_mul_block := fun a d => by
        rw [block_eq]
        refine (conjTranspose_mul _ (star_cup a d)).trans ?_
        rw [smul_vecMulVec_cup h hβ, add_zero]
        rfl
      renormalization := fun _ _ _ _ k m n l => renormalization k m n l }

/-- When the eigenvalue exceeds two, no parameter makes the connection biunitary. -/
theorem not_isBiunitary_of_two_lt [Fintype V] [DecidableEq V] [Nonempty V] {β : ℝ}
    (h : G.IsPerronFrobenius β μ) (hβ : 2 < β) (ε : Circle) :
    ¬ (temperleyLiebConnection G μ hμ ε).IsBiunitary := by
  rw [isBiunitary_iff h]
  intro h1
  have h2 : ‖(ε : ℂ) ^ 2 + (ε : ℂ)⁻¹ ^ 2‖ ≤ 1 + 1 :=
    (norm_add_le _ _).trans_eq (by simp [Circle.norm_coe])
  rw [h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg h.1.le] at h2
  linarith

theorem exp_sq_add (t : ℝ) :
    (Circle.exp t : ℂ) ^ 2 + (Circle.exp t : ℂ)⁻¹ ^ 2 = (2 * Real.cos (2 * t) : ℝ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.two_cos, Circle.coe_exp,
    ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  congr 2 <;> ring

/-- The eigenvalue of a Dynkin diagram with Coxeter number `N` is `2 cos (π / N)`, and the parameter
`i exp (π i / 2 N)` fits it. -/
theorem isBiunitary_coxeter [Fintype V] [DecidableEq V] [Nonempty V] {N : ℕ}
    (h : G.IsPerronFrobenius (2 * Real.cos (Real.pi / N)) μ)
    (hε : (ε : ℂ) = Complex.I * Complex.exp (Real.pi * Complex.I / (2 * N))) :
    (temperleyLiebConnection G μ hμ ε).IsBiunitary := by
  have h1 : ε = Circle.exp (Real.pi / 2 + Real.pi / (2 * N)) := by
    ext
    rw [hε, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
    congr 1
    · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
    · congr 1
      push_cast
      ring
  have h2 : 2 * (Real.pi / 2 + Real.pi / (2 * N)) = Real.pi / N + Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ two_ne_zero, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero,
      add_comm]
  rw [isBiunitary_iff h, h1, exp_sq_add, h2, Real.cos_add_pi, mul_neg, Complex.ofReal_neg]

open FourGraphs.Sanity in
/-- The Dynkin diagram `A₃` has Coxeter number four. -/
theorem isBiunitary_pathThree
    (hε : (ε : ℂ) = Complex.I * Complex.exp (Real.pi * Complex.I / (2 * (4 : ℕ)))) :
    (temperleyLiebConnection (pathThree true) weightThree weightThree_pos ε).IsBiunitary := by
  refine isBiunitary_coxeter ?_ hε
  rw [Nat.cast_ofNat, Real.cos_pi_div_four, mul_div_cancel₀ _ two_ne_zero]
  exact isPerronFrobenius_pathThree true

open FourGraphs.Sanity in
/-- The parameter one gives no biunitary connection on `A₃`. -/
theorem not_isBiunitary_pathThree :
    ¬ (temperleyLiebConnection (pathThree true) weightThree weightThree_pos 1).IsBiunitary := by
  rw [isBiunitary_iff (isPerronFrobenius_pathThree true), Circle.coe_one, inv_one, one_pow]
  intro h
  have h1 : (1 + 1 : ℝ) = -√2 := by exact_mod_cast h
  linarith [Real.sqrt_nonneg 2]

/-! ### Graphs without multiple edges -/

/-- On a graph without multiple edges the value of a cell depends on its corners. -/
theorem of_adj_le_one [DecidableEq V] (h : ∀ v w, G.adj v w ≤ 1) {a b c d : V} (k : Fin (G.adj a b))
    (m : Fin (G.adj a c)) (n : Fin (G.adj b d)) (l : Fin (G.adj c d)) :
    temperleyLiebConnection G μ hμ ε k m n l =
      (if b = c then (ε : ℂ) else 0) +
        if a = d then (ε : ℂ)⁻¹ * (√(μ b * μ c) / μ a : ℝ) else 0 := by
  classical
  have h0 : ∀ v w, Subsingleton (Fin (G.adj v w)) := fun v w =>
    Fin.subsingleton_iff_le_one.2 (h v w)
  have h1 : ((⟨a, c, m⟩ : G.Dart) = ⟨a, b, k⟩ ∧ (⟨c, d, l⟩ : G.Dart) = ⟨b, d, n⟩) ↔ b = c := by
    constructor
    · exact fun e => (congrArg BipartiteMultigraph.Dart.dst e.1).symm
    · rintro rfl
      rw [(h0 _ _).elim m k, (h0 _ _).elim l n]
      exact ⟨rfl, rfl⟩
  have h2 : ((⟨c, d, l⟩ : G.Dart) = (⟨a, c, m⟩ : G.Dart).rev ∧
      (⟨b, d, n⟩ : G.Dart) = (⟨a, b, k⟩ : G.Dart).rev) ↔ a = d := by
    constructor
    · exact fun e => (congrArg BipartiteMultigraph.Dart.dst e.1).symm
    · rintro rfl
      exact ⟨congrArg _ ((h0 _ _).elim _ _), congrArg _ ((h0 _ _).elim _ _)⟩
  have key : (if (⟨a, c, m⟩ : G.Dart) = ⟨a, b, k⟩ ∧ (⟨c, d, l⟩ : G.Dart) = ⟨b, d, n⟩
          then (ε : ℂ) else 0) +
        (if (⟨c, d, l⟩ : G.Dart) = (⟨a, c, m⟩ : G.Dart).rev ∧
          (⟨b, d, n⟩ : G.Dart) = (⟨a, b, k⟩ : G.Dart).rev
          then (ε : ℂ)⁻¹ * (√(μ b * μ c / (μ a * μ d)) : ℝ) else 0) =
      (if b = c then (ε : ℂ) else 0) +
        if a = d then (ε : ℂ)⁻¹ * (√(μ b * μ c) / μ a : ℝ) else 0 := by
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
    congr 1
    split_ifs with e
    · rw [← e, Real.sqrt_div' _ (mul_self_nonneg _), Real.sqrt_mul_self (hμ a).le]
    · rfl
  exact key

end Published2.Paragroup.TemperleyLiebSanity
