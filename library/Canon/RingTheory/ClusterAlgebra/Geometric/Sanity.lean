import Canon.RingTheory.ClusterAlgebra.Geometric
import Canon.Lemmas.RingTheory.ClusterAlgebra.RankTwoPattern
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MvPolynomial ClusterAlgebra ClusterAlgebra.ExchangePattern

namespace ClusterAlgebra.GeometricSanity

/-- `[[0, b], [-c, 0]]` with `b, c > 0` is skew-symmetrizable, with `D = diag(c, b)`. -/
theorem rankTwo_isSkewSymmetrizable (b c : ℤ) (hb : 0 < b) (hc : 0 < c) :
    (!![0, b; -c, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizable := by
  refine ⟨![c, b], fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> simp [hb, hc]
  · fin_cases i <;> fin_cases j <;> simp <;> ring

/-- A sign-skew-symmetric `3 × 3` matrix violating the cycle condition `b₁₂b₂₃b₃₁ = -b₂₁b₃₂b₁₃`. -/
def cycleMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, -1; -1, 0, 2; 1, -1, 0]

/-- Non-instance (rank 3): `cycleMatrix` is sign-skew-symmetric but not
skew-symmetrizable. -/
theorem cycleMatrix_signSkew_not_isSkewSymmetrizable :
    (∀ i j, 0 < cycleMatrix i j ↔ cycleMatrix j i < 0) ∧ ¬ cycleMatrix.IsSkewSymmetrizable := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [cycleMatrix]
  rintro ⟨d, hd, h⟩
  have h01 := h 0 1
  have h02 := h 0 2
  have h12 := h 1 2
  have := hd 0
  simp [cycleMatrix] at h01 h02 h12
  omega

/-- Characterisation: a skew-symmetrizable matrix has zero diagonal and is sign-skew-symmetric. -/
theorem diag_eq_zero_and_signSkew {I : Type*} {B : Matrix I I ℤ} (h : B.IsSkewSymmetrizable)
    (i j : I) : B i i = 0 ∧ (0 < B i j → B j i < 0) := by
  obtain ⟨d, hd, hB⟩ := h
  have hi := hd i
  have hj := hd j
  have hii := hB i i
  have hij := hB i j
  constructor
  · have h0 : d i * B i i = 0 := by linarith
    exact (mul_eq_zero.1 h0).resolve_left hi.ne'
  · intro hpos
    by_contra hc
    nlinarith [mul_nonneg hj.le (not_lt.1 hc), mul_pos hi hpos]

/-- Matrix form: `B` is skew-symmetrizable exactly when `DB` is skew-symmetric for a diagonal
matrix `D` whose diagonal entries are positive integers. -/
theorem isSkewSymmetrizable_iff_diagonal_mul {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℤ) :
    B.IsSkewSymmetrizable ↔
      ∃ d : I → ℤ, (∀ i, 0 < d i) ∧ (Matrix.diagonal d * B).transpose = -(Matrix.diagonal d * B) := by
  constructor
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, ?_⟩
    ext i j
    simp [Matrix.diagonal_mul, h j i]
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, fun i j => ?_⟩
    have hji := congrFun (congrFun h j) i
    simpa [Matrix.diagonal_mul] using hji

/-- A skew-symmetric integer matrix is skew-symmetrizable, with `D = 1`. -/
theorem isSkewSymmetrizable_of_transpose_eq_neg {I : Type*} {B : Matrix I I ℤ}
    (h : B.transpose = -B) : B.IsSkewSymmetrizable := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun i j => ?_⟩
  have hji := congrFun (congrFun h j) i
  simpa using hji

/-- Type `B₂`: `[[0, 1], [-2, 0]]` is skew-symmetrizable, by `D = diag(2, 1)`, and it is not
skew-symmetric, so `D = 1` does not serve. -/
theorem typeB₂_isSkewSymmetrizable_not_skewSymmetric :
    (!![0, 1; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizable ∧
      (!![0, 1; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ).transpose ≠ -!![0, 1; -2, 0] := by
  refine ⟨⟨![2, 1], fun i => ?_, fun i j => ?_⟩, fun h => ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp
  · have h01 := congrFun (congrFun h 0) 1
    simp at h01

/-- Non-instance: the nonzero symmetric matrix `[[0, 1], [1, 0]]` is not skew-symmetrizable. -/
theorem symmetric_not_isSkewSymmetrizable :
    ¬ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizable := by
  rintro ⟨d, hd, h⟩
  have h01 := h 0 1
  have h0 := hd 0
  have h1 := hd 1
  simp at h01
  omega

/-- Rank 1: the only skew-symmetrizable `1 × 1` matrix is `(0)`. -/
theorem isSkewSymmetrizable_fin_one_iff (B : Matrix (Fin 1) (Fin 1) ℤ) :
    B.IsSkewSymmetrizable ↔ B = 0 := by
  constructor
  · intro h
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact (diag_eq_zero_and_signSkew h 0 0).1
  · rintro rfl
    exact ⟨fun _ => 1, fun _ => one_pos, fun i j => by simp⟩

/-- The negative of a skew-symmetrizable matrix is skew-symmetrizable, with the same `D`: the
sign `(-1)^m` in (4.5) does no harm. -/
theorem neg_isSkewSymmetrizable {I : Type*} {B : Matrix I I ℤ} (h : B.IsSkewSymmetrizable) :
    (-B).IsSkewSymmetrizable := by
  obtain ⟨d, hd, hB⟩ := h
  exact ⟨d, hd, fun i j => by simp [hB i j]⟩

/-- For an infinite index set it matters which factor is scaled: the matrix on `ℕ` with entries
`b_{i,i+1} = 2` and `b_{i+1,i} = -1` is skew-symmetrizable, with `d_i = 2 ^ i`, but its transpose is
not, because there `d_i = 2 d_{i+1}` for all `i`. -/
theorem isSkewSymmetrizable_doubling_not_transpose (B : Matrix ℕ ℕ ℤ)
    (hB : ∀ i j, B i j = if j = i + 1 then 2 else if i = j + 1 then -1 else 0) :
    B.IsSkewSymmetrizable ∧ ¬ B.transpose.IsSkewSymmetrizable := by
  have h2 (n : ℕ) : n ≠ n + 1 + 1 := by omega
  refine ⟨⟨fun i => 2 ^ i, fun i => by positivity, fun i j => ?_⟩, ?_⟩
  · rcases eq_or_ne j (i + 1) with rfl | h
    · simp [hB, h2, pow_succ]
    rcases eq_or_ne i (j + 1) with rfl | h'
    · simp [hB, h2, pow_succ]
    · simp [hB, h, h']
  · rintro ⟨d, hd, h⟩
    have hn (n : ℕ) : d 0 = 2 ^ n * d n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have := h n (n + 1)
        simp [hB, h2] at this
        rw [ih, this]
        ring
    have h3 : ((d 0).toNat : ℤ) < 2 ^ (d 0).toNat := mod_cast Nat.lt_two_pow_self
    nlinarith [hn (d 0).toNat, hd (d 0).toNat, Int.self_le_toNat (d 0)]

/-- Edges are undirected: `t —i— t'` implies `t' —i— t`. -/
theorem step_step {I : Type*} [DecidableEq I] (i : I) (t : RegularTree I) :
    (t.step i).step i = t := by
  apply Subtype.ext
  obtain ⟨_ | ⟨j, _ | ⟨k, w⟩⟩, h⟩ := t
  · simp [RegularTree.step]
  · by_cases hj : j = i <;> simp [RegularTree.step, hj]
  · by_cases hj : j = i
    · have hk : k ≠ i := fun e => (List.isChain_cons_cons.1 h).1 (hj.trans e.symm)
      simp [RegularTree.step, hj, hk]
    · simp [RegularTree.step, hj]

/-- Rank 1: `𝕋₁` is a single edge `t₀ — t₁`. -/
theorem regularTree_fin_one (t : RegularTree (Fin 1)) :
    t = RegularTree.root ∨ t = RegularTree.root.step 0 := by
  obtain ⟨_ | ⟨a, _ | ⟨a', w⟩⟩, h⟩ := t
  · exact Or.inl rfl
  · obtain rfl := Subsingleton.elim a 0
    exact Or.inr rfl
  · exact ((List.isChain_cons_cons.1 h).1 (Subsingleton.elim _ _)).elim

section General

variable {P I : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I]

/-- (4.2), first half: `M_j(t) = p_j(t) ∏_{b_ij(t) > 0} x_i^{b_ij(t)}`. -/
theorem exp_eq_max (M : ExchangePattern P I) (t : RegularTree I) (i j : I) :
    ((M.mono t j).exp i : ℤ) = max (M.exchangeMatrix t i j) 0 := by
  simp only [exchangeMatrix, Matrix.of_apply]
  by_cases h : (M.mono t j).exp i = 0
  · rw [h]; omega
  · rw [M.exp_step t j i h]; omega

/-- (4.2), second half: `M_j(t') = p_j(t') ∏_{b_ij(t) < 0} x_i^{-b_ij(t)}`. -/
theorem exp_step_eq_max (M : ExchangePattern P I) (t : RegularTree I) (i j : I) :
    ((M.mono (t.step j) j).exp i : ℤ) = max (-M.exchangeMatrix t i j) 0 := by
  simp only [exchangeMatrix, Matrix.of_apply]
  by_cases h : (M.mono t j).exp i = 0
  · rw [h]; omega
  · rw [M.exp_step t j i h]; omega

/-- Degenerate: the diagonal of `B(t)` vanishes, by (2.4). -/
theorem exchangeMatrix_diag (M : ExchangePattern P I) (t : RegularTree I) (j : I) :
    M.exchangeMatrix t j j = 0 := by
  simp [exchangeMatrix, M.exp_self]

/-- Across the edge `t —j— t'` the `j`-th column changes sign: `b_ij(t') = -b_ij(t)`. -/
theorem exchangeMatrix_step_self (M : ExchangePattern P I) (t : RegularTree I) (i j : I) :
    M.exchangeMatrix (t.step j) i j = -M.exchangeMatrix t i j := by
  simp [exchangeMatrix, step_step]

/-- Test (type `A₂`, exchange relations `x_j x_j' = 1 + x_{1-j}`): the exchange matrix at the
base vertex is `[[0, 1], [-1, 0]]`; the entry `b_01 = 1` is the exponent of `x_0` in
`M_1(t₀) = x_0`, and `b_10 = -1` is minus the exponent of `x_1` in `M_0(t₁) = x_1`. -/
theorem a₂Pattern_exchangeMatrix_root (P : Type*) [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] :
    (GeometricA2Example.a₂Pattern P).exchangeMatrix RegularTree.root = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exchangeMatrix, GeometricA2Example.a₂Pattern, GeometricA2Example.a₂Mono,
      RegularTree.root, RegularTree.step]

/-- Test, equation (4.5) at `m = 0`: the rank-two pattern with exchange relations
`y_{m-1} y_{m+1} = y_m^b + 1`, `y_m^c + 1` has `B(t₀) = [[0, b], [-c, 0]]`, which is
skew-symmetrizable by `D = diag(c, b)`. -/
theorem rankTwoPattern_exchangeMatrix_root (P : Type*) [CommGroup P]
    [IsDomain (MonoidAlgebra ℤ P)] (b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    (GeometricA2Example.rankTwoPattern P b c hb hc).exchangeMatrix RegularTree.root =
        !![0, (b : ℤ); -c, 0] ∧
      ((GeometricA2Example.rankTwoPattern P b c hb hc).exchangeMatrix
        RegularTree.root).IsSkewSymmetrizable := by
  have h : (GeometricA2Example.rankTwoPattern P b c hb hc).exchangeMatrix RegularTree.root =
      !![0, (b : ℤ); -c, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exchangeMatrix, GeometricA2Example.rankTwoPattern, GeometricA2Example.rankTwoMono,
        RegularTree.root, RegularTree.step]
  refine ⟨h, ?_⟩
  rw [h]
  exact rankTwo_isSkewSymmetrizable b c (by exact_mod_cast hb) (by exact_mod_cast hc)

/-- The root of `𝕋_J` goes to the chosen base vertex `t₀`: `M'_j(t₀) = M_j(t₀)`. -/
theorem restrictMono_root_coeff (M : ExchangePattern P I) (J : Set I) (t₀ : RegularTree I)
    (j : J) : (M.restrictMono J t₀ RegularTree.root j).coeff.1 = (M.mono t₀ j).coeff :=
  rfl

/-- Nothing is lost: the `J`-exponents and the `x`-part of the coefficient recover `M_j`. -/
theorem restrictMono_exp (M : ExchangePattern P I) (J : Set I) (t₀ : RegularTree I)
    (t : RegularTree J) (j : J) :
    (∀ i : J, ((M.restrictMono J t₀ t j).exp i : ℤ) =
      (M.mono (RegularTree.inclusion J t₀ t) j).exp i) ∧
    ∀ i : ↥Jᶜ, Multiplicative.toAdd (M.restrictMono J t₀ t j).coeff.2 i =
      (M.mono (RegularTree.inclusion J t₀ t) j).exp i :=
  ⟨fun i => by simp [restrictMono, Finsupp.subtypeDomain_apply],
    fun i => by simp [restrictMono, Finsupp.subtypeDomain_apply, Finsupp.mapRange_apply]⟩

/-- `ι : 𝕋_J → 𝕋_I` sends the `j`-edge at `t` to the `j`-edge at `ι t`. -/
theorem inclusion_step (J : Set I) (t₀ : RegularTree I) (t : RegularTree J) (j : J) :
    RegularTree.inclusion J t₀ (t.step j) = (RegularTree.inclusion J t₀ t).step (j : I) := by
  obtain ⟨_ | ⟨k, w⟩, hw⟩ := t
  · rfl
  · by_cases hk : k = j
    · subst hk
      have hs : RegularTree.step k ⟨k :: w, hw⟩ = ⟨w, hw.tail⟩ := by simp [RegularTree.step]; rfl
      rw [hs]
      exact (step_step (k : I) _).symm
    · have hs : RegularTree.step j ⟨k :: w, hw⟩ =
          ⟨j :: k :: w, List.isChain_cons_cons.2 ⟨Ne.symm hk, hw⟩⟩ := by
        simp [RegularTree.step, hk]; rfl
      rw [hs]
      rfl

/-- `π` sends an `a`-edge to an `f a`-edge and collapses it when `f a = none`. -/
theorem collapse_step {K : Type*} [DecidableEq K] (f : I → Option K) (t : RegularTree I) (a : I) :
    (t.step a).collapse f = (f a).elim (t.collapse f) (RegularTree.step · (t.collapse f)) := by
  obtain ⟨_ | ⟨k, w⟩, hw⟩ := t
  · rfl
  · by_cases hk : k = a
    · subst hk
      have hs : RegularTree.step k ⟨k :: w, hw⟩ = ⟨w, hw.tail⟩ := by simp [RegularTree.step]; rfl
      rw [hs]
      cases hf : f k with
      | none => simp [RegularTree.collapse, hf]
      | some b => simp [RegularTree.collapse, hf, step_step]
    · have hs : RegularTree.step a ⟨k :: w, hw⟩ =
          ⟨a :: k :: w, List.isChain_cons_cons.2 ⟨Ne.symm hk, hw⟩⟩ := by
        simp [RegularTree.step, hk]; rfl
      rw [hs]
      rfl

variable {P₂ I₂ : Type*} [CommGroup P₂] [IsDomain (MonoidAlgebra ℤ P₂)] [DecidableEq I₂]

/-- On the `inl i`-edge at `t₀`, the product reads `M₁` on the `i`-edge at `t₀`. -/
theorem prodMono_step_inl (M₁ : ExchangePattern P I) (M₂ : ExchangePattern P₂ I₂) (i : I) :
    M₁.prodMono M₂ (RegularTree.root.step (.inl i)) (.inl i) =
      ⟨((M₁.mono (RegularTree.root.step i) i).coeff, 1),
        (M₁.mono (RegularTree.root.step i) i).exp.mapDomain .inl⟩ :=
  rfl

/-- An `I₂`-edge is collapsed by `π₁`: `M_{inl i}` across an `inr k`-edge at `t₀` is `M₁,i(t₀)`. -/
theorem prodMono_step_inr (M₁ : ExchangePattern P I) (M₂ : ExchangePattern P₂ I₂) (i : I)
    (k : I₂) : M₁.prodMono M₂ (RegularTree.root.step (.inr k)) (.inl i) =
      ⟨((M₁.mono RegularTree.root i).coeff, 1), (M₁.mono RegularTree.root i).exp.mapDomain .inl⟩ :=
  rfl

end General

section Universal

variable {I : Type*} [DecidableEq I]

/-- (5.1) holds in the universal coefficient group, in the form
`p_i(t₁) p_i(t₃) p_j(t₃)^{[b_ji(t₃)]₊} = p_i(t₂) p_i(t₄) p_j(t₂)^{[b_ji(t₂)]₊}`. -/
theorem gen_relation (B : RegularTree I → Matrix I I ℤ) (t : RegularTree I) {i j : I}
    (h : i ≠ j) :
    UniversalCoefficientGroup.gen B t i * UniversalCoefficientGroup.gen B ((t.step i).step j) i *
        UniversalCoefficientGroup.gen B ((t.step i).step j) j ^ max (B ((t.step i).step j) j i) 0 =
      UniversalCoefficientGroup.gen B (t.step i) i *
          UniversalCoefficientGroup.gen B (((t.step i).step j).step i) i *
        UniversalCoefficientGroup.gen B (t.step i) j ^ max (B (t.step i) j i) 0 := by
  simp only [UniversalCoefficientGroup.gen, ← ofAdd_add, ← ofAdd_zsmul, ← QuotientAddGroup.mk_add,
    ← QuotientAddGroup.mk_zsmul]
  refine congrArg Multiplicative.ofAdd ?_
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact AddSubgroup.subset_closure ⟨t, i, j, h, by dsimp only; abel⟩

/-- Rank 1 has no relations: `p(t₀) ≠ p(t₁)`, so the group is not trivialised. -/
theorem gen_root_ne_gen_step (B : RegularTree (Fin 1) → Matrix (Fin 1) (Fin 1) ℤ) :
    UniversalCoefficientGroup.gen B RegularTree.root 0 ≠
      UniversalCoefficientGroup.gen B (RegularTree.root.step 0) 0 := by
  have hR : universalRelators B = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, i, j, hij, _⟩ => hij (Subsingleton.elim i j)
  intro h
  rw [UniversalCoefficientGroup.gen, UniversalCoefficientGroup.gen] at h
  have h' := Multiplicative.ofAdd.injective h
  rw [QuotientAddGroup.eq_iff_sub_mem, hR, AddSubgroup.closure_empty, AddSubgroup.mem_bot,
    sub_eq_zero] at h'
  have h'' := congrArg (fun x => x.1.1) (FreeAbelianGroup.of_injective h')
  exact absurd h'' (by decide)

end Universal

/-- The coefficient semifield of the tests, `Trop(b, c)`. -/
abbrev Q : Type := TropicalSemifield (Fin 2)

/-- The generator `b`. -/
abbrev b : Q := TropicalSemifield.gen 0

/-- The rank-1 family `M(t₀) = p`, `M(t₁) = q`. -/
def rankOneMono (p q : Q) : RegularTree (Fin 1) → Fin 1 → ExchangeMonomial Q (Fin 1) :=
  fun t _ => if t.1 = [] then ⟨p, 0⟩ else ⟨q, 0⟩

theorem rankOneMono_exp (p q : Q) (t : RegularTree (Fin 1)) (j : Fin 1) :
    (rankOneMono p q t j).exp = 0 := by
  unfold rankOneMono; split <;> rfl

/-- The rank-1 pattern with coefficients `p`, `q`. -/
def rankOne (p q : Q) : ExchangePattern Q (Fin 1) where
  mono := rankOneMono p q
  exp_self t j := by simp [rankOneMono_exp]
  exp_step t j i h := by simp [rankOneMono_exp] at h
  exp_iff t i j := by simp [rankOneMono_exp]
  ratio _ i j h := absurd (Subsingleton.elim i j) h

section Tropical

variable {I I' : Type*} [DecidableEq I] [IsDomain (MonoidAlgebra ℤ (TropicalSemifield I'))]

/-- Prop 5.8 form: for a normalized pattern, `p_j(t) = ∏ p_i^{[c_ij(t)]₊}`. -/
theorem coeff_eq_max (M : ExchangePattern (TropicalSemifield I') I) (hM : M.IsNormalized)
    (t : RegularTree I) (i : I') (j : I) :
    Tropical.untrop ((M.mono t j).coeff i) = max (M.coefficientMatrix t i j) 0 := by
  have h : Tropical.untrop ((M.mono t j).coeff i + (M.mono (t.step j) j).coeff i) = 0 :=
    congrArg (fun p : TropicalSemifield I' => Tropical.untrop (p i)) (hM t j)
  rw [Tropical.untrop_add] at h
  simp only [coefficientMatrix, Matrix.of_apply]
  omega

/-- `M(t₀) = 1`, `M(t₁) = b` has `C(t₀) = (-1, 0)ᵀ`: `b` sits on the far end of the edge. -/
theorem coefficientMatrix_rankOne :
    (rankOne 1 b).coefficientMatrix RegularTree.root 0 0 = -1 ∧
      (rankOne 1 b).coefficientMatrix RegularTree.root 1 0 = 0 := by
  decide

/-- Agreement: the principal part of `B̃(t)` is `B(t)`. -/
theorem toRows₁_extendedExchangeMatrix (M : ExchangePattern (TropicalSemifield I') I)
    (t : RegularTree I) : (M.extendedExchangeMatrix t).toRows₁ = M.exchangeMatrix t := by
  ext i j; rfl

/-- Agreement: the rows of `B̃(t)` indexed by `I'` form `C(t)`. -/
theorem toRows₂_extendedExchangeMatrix (M : ExchangePattern (TropicalSemifield I') I)
    (t : RegularTree I) : (M.extendedExchangeMatrix t).toRows₂ = M.coefficientMatrix t := by
  ext i j; rfl

/-- Characterisation: over `Trop`, normalization already forces nonnegative exponents. -/
theorem isGeometricType_iff_isNormalized [Finite I']
    (M : ExchangePattern (TropicalSemifield I') I) :
    M.IsGeometricType ↔ M.IsNormalized := by
  refine ⟨And.left, fun hM => ⟨hM, fun t j i => ?_⟩⟩
  rw [coeff_eq_max M hM]
  exact le_max_right _ _

omit [IsDomain (MonoidAlgebra ℤ (TropicalSemifield I'))] in
/-- Over `Trop(p_i : i ∈ I')`, `I'` finite, a nonnegative element is the monomial `∏ p_i^{a_i}`. -/
theorem eq_prod_gen_pow [DecidableEq I'] [Fintype I'] (p : TropicalSemifield I')
    (hp : ∀ i, 0 ≤ Tropical.untrop (p i)) :
    p = ∏ i, TropicalSemifield.gen i ^ (Tropical.untrop (p i)).toNat := by
  funext k
  rw [Finset.prod_apply, Finset.prod_eq_single k]
  · apply Tropical.untrop_injective
    have := hp k
    simp [TropicalSemifield.gen]
    omega
  · intro i _ hi
    simp [TropicalSemifield.gen, Pi.mulSingle_eq_of_ne' hi]
  · simp

/-- Ground ring: for a pattern of geometric type every coefficient `p_j(t)` lies in
`ℤ[p_i : i ∈ I']`. -/
theorem coeff_mem_closure_gen [DecidableEq I'] [Finite I']
    (M : ExchangePattern (TropicalSemifield I') I) (hM : M.IsGeometricType) (t : RegularTree I)
    (j : I) : MonoidAlgebra.of ℤ _ (M.mono t j).coeff ∈ Subring.closure
      (Set.range fun i : I' => MonoidAlgebra.of ℤ _ (TropicalSemifield.gen i)) := by
  cases nonempty_fintype I'
  rw [eq_prod_gen_pow _ (hM.2 t j), map_prod]
  exact Subring.prod_mem _ fun i _ => by
    rw [map_pow]; exact Subring.pow_mem _ (Subring.subset_closure (Set.mem_range_self i)) _

/-- Characterisation: `𝒜(B̃) = 𝒜_A(M)` with ground ring `A = ℤ[p_i : i ∈ I']`. -/
theorem geometricClusterAlgebra_eq_clusterAlgebra [DecidableEq I'] [Finite I']
    (M : ExchangePattern (TropicalSemifield I') I) (hM : M.IsGeometricType) :
    M.geometricClusterAlgebra hM = M.clusterAlgebra (Subring.closure
      (Set.range fun i : I' => MonoidAlgebra.of ℤ _ (TropicalSemifield.gen i)))
      (coeff_mem_closure_gen M hM) := by
  refine le_antisymm (Subring.closure_mono (Set.union_subset_union_left _ ?_))
    (Subring.closure_le.2 (Set.union_subset ?_ (Set.subset_union_right.trans
      Subring.subset_closure)))
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, Subring.subset_closure ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    have h : algebraMap _ (AmbientField (TropicalSemifield I') I) a ∈
        (Subring.closure _).map (algebraMap _ _) := ⟨a, ha, rfl⟩
    rw [RingHom.map_closure] at h
    refine Subring.closure_mono (Set.subset_union_of_subset_left ?_ _) h
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-- Every coefficient `p_j(t)` lies in `𝒜(B̃)`. -/
theorem coeff_mem_geometricClusterAlgebra [DecidableEq I'] [Finite I']
    (M : ExchangePattern (TropicalSemifield I') I) (hM : M.IsGeometricType) (t : RegularTree I)
    (j : I) : algebraMap _ (AmbientField (TropicalSemifield I') I)
      (MonoidAlgebra.of ℤ _ (M.mono t j).coeff) ∈ M.geometricClusterAlgebra hM := by
  rw [geometricClusterAlgebra_eq_clusterAlgebra]
  exact Subring.subset_closure (Or.inl ⟨_, coeff_mem_closure_gen M hM t j, rfl⟩)

/-- The generators `p_i` of the coefficient semifield lie in `𝒜(B̃)`. -/
theorem gen_mem_geometricClusterAlgebra [DecidableEq I'] [Finite I']
    (M : ExchangePattern (TropicalSemifield I') I) (hM : M.IsGeometricType) (i : I') :
    algebraMap _ (AmbientField (TropicalSemifield I') I)
        (MonoidAlgebra.of ℤ _ (TropicalSemifield.gen i)) ∈ M.geometricClusterAlgebra hM :=
  Subring.subset_closure (Or.inl ⟨i, rfl⟩)

/-- Every cluster variable lies in `𝒜(B̃)`. -/
theorem cluster_mem_geometricClusterAlgebra [DecidableEq I'] [Finite I']
    (M : ExchangePattern (TropicalSemifield I') I) (hM : M.IsGeometricType) (t : RegularTree I)
    (j : I) : M.cluster t j ∈ M.geometricClusterAlgebra hM :=
  Subring.subset_closure (Or.inr (Set.mem_iUnion.2 ⟨t, Set.mem_range_self j⟩))

end Tropical

/-- Instance (`SL₂` with coefficient `b`): `M(t₀) = 1`, `M(t₁) = b` is of geometric type. -/
theorem rankOne_one_b_isGeometricType : (rankOne 1 b).IsGeometricType := by
  refine ⟨fun t j => ?_, fun t j i => ?_⟩
  · obtain rfl := Subsingleton.elim j 0
    rcases regularTree_fin_one t with rfl | rfl <;> decide
  · obtain rfl := Subsingleton.elim j 0
    rcases regularTree_fin_one t with rfl | rfl <;> fin_cases i <;> decide

/-- Non-instance: `M(t₀) = M(t₁) = b` is not normalized (`b ⊕ b = b ≠ 1`). -/
theorem rankOne_b_b_not_isGeometricType : ¬ (rankOne b b).IsGeometricType := fun h => by
  have := h.1 RegularTree.root 0
  revert this
  decide

/-- `𝕋_{3,2}` in `𝕋_3` along `t₀ —0— [0] —1— [1, 0] —2— [2, 1, 0]`. -/
def ex : CaterpillarTree (Fin 3) 2 where
  tail := RegularTree.root
  label := ![0, 1, 2]
  label_ne l := by fin_cases l <;> decide
  one_le := by norm_num

/-- The head of `ex` is the end of the path, `[2, 1, 0]`. -/
theorem ex_head : ex.head.1 = [2, 1, 0] := by decide

/-- `t_tail` is not on the spine. -/
theorem ex_tail_not_mem_spine : ex.tail ∉ ex.spine := by
  rintro ⟨k, hk⟩
  have := congrArg Subtype.val hk
  fin_cases k <;> revert this <;> decide

/-- `t_head` is a vertex of `𝕋_{n,m}`: a neighbour of `s_m`. -/
theorem ex_head_mem_vertices : ex.head ∈ ex.vertices :=
  Or.inr ⟨ex.vertex 2, ⟨1, rfl⟩, 2, rfl⟩

/-- A caterpillar needs `n ≥ 2` labels: the two edges at `s₁` differ. -/
theorem CaterpillarTree.nontrivial {I : Type*} {m : ℕ} (c : CaterpillarTree I m) : Nontrivial I :=
  ⟨⟨_, _, c.label_ne ⟨0, c.one_le⟩⟩⟩

/-- `𝕋_{2,1}` in `𝕋_2` along `t₀ —0— [0] —1— [1, 0]`. -/
def ex₁ : CaterpillarTree (Fin 2) 1 where
  tail := RegularTree.root
  label := ![0, 1]
  label_ne l := by fin_cases l; decide
  one_le := le_rfl

theorem one_coeff_nonneg {σ P : Type*} [CommGroup P] (α : σ →₀ ℕ) (g : P) :
    0 ≤ (((1 : MvPolynomial σ (MonoidAlgebra ℤ P)).coeff α).coeff g) := by
  classical
  rw [coeff_one]
  split_ifs
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> decide
  · simp

theorem X_coeff_nonneg {σ P : Type*} [CommGroup P] (j : σ) (α : σ →₀ ℕ) (g : P) :
    0 ≤ (((X j : MvPolynomial σ (MonoidAlgebra ℤ P)).coeff α).coeff g) := by
  classical
  rw [coeff_X]
  split_ifs
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> decide
  · simp

section ExchangeData

variable (P : Type*) [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)]

/-- The constant polynomials `1` on `𝕋_{2,1}`; there is no instance of (3.2), so no `C`. -/
noncomputable def ex₁Ones : ex₁.ExchangeData P where
  poly _ _ := 1
  poly_eq _ _ _ _ := rfl
  nonneg _ _ α g := one_coeff_nonneg α g
  ne_zero _ _ := one_ne_zero
  degreeOf_self _ j := degreeOf_one j
  not_X_dvd _ _ _ := fun ⟨q, hq⟩ => by
    have := congrArg (MvPolynomial.eval (0 : Fin 2 → MonoidAlgebra ℤ P)) hq
    simp at this
  laurent _ h := absurd h (by omega)
  laurent_nonneg _ h := absurd h (by omega)
  spine_rel _ h := absurd h (by omega)

/-- Non-vacuity: the constant polynomials `1` satisfy (3.1)-(3.2) on `𝕋_{2,1}`. -/
theorem exchangeData_nonempty : Nonempty (ex₁.ExchangeData P) :=
  ⟨ex₁Ones P⟩

/-- The ground ring of the constant data `1` on `𝕋_{2,1}` is the prime subring `ℤ · 1`. -/
theorem groundRing_ex₁Ones : (ex₁Ones P).groundRing = ⊥ := by
  refine le_bot_iff.1 (Subring.closure_le.2 ?_)
  rintro x (hx | hx)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    have : x = 1 := by simpa [ex₁Ones] using hi
    exact this ▸ one_mem _
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    obtain ⟨h, -⟩ := Set.mem_iUnion.1 hk
    omega

/-- Non-instance of (3.1): `1 + x₀` on a `0`-edge involves `x₀`, and `x₀` is divisible by `x₀`. -/
theorem ex₁_not_exchangeData :
    (¬ ∃ E : ex₁.ExchangeData P, E.poly 0 0 = 1 + X 0) ∧
      ¬ ∃ E : ex₁.ExchangeData P, E.poly 0 1 = X 0 := by
  refine ⟨fun ⟨E, hE⟩ => ?_, fun ⟨E, hE⟩ => E.not_X_dvd 0 0 1 (hE ▸ dvd_rfl)⟩
  have h := E.degreeOf_self 0 0
  have hm : Finsupp.single (0 : Fin 2) 1 ∈ (E.poly 0 0).support := by
    rw [hE, mem_support_iff, coeff_add, coeff_one, coeff_X, if_neg]
    · simp
    · exact (Finsupp.single_ne_zero.2 one_ne_zero).symm
  have := monomial_le_degreeOf 0 hm
  simp [h] at this

/-- `𝕋_{2,2}` in `𝕋_2` along `t₀ —0— [0] —1— [1, 0] —0— [0, 1, 0]`. -/
def ex₂ : CaterpillarTree (Fin 2) 2 where
  tail := RegularTree.root
  label := ![0, 1, 0]
  label_ne l := by fin_cases l <;> decide
  one_le := by norm_num

omit [IsDomain (MonoidAlgebra ℤ P)] in
theorem var_ne_zero (i : Fin 2) : (AmbientField.var i : AmbientField P (Fin 2)) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i)

omit [IsDomain (MonoidAlgebra ℤ P)] in
theorem one_add_var_ne_zero (i : Fin 2) :
    (1 + AmbientField.var i : AmbientField P (Fin 2)) ≠ 0 := by
  have : (1 + AmbientField.var i : AmbientField P (Fin 2)) =
      algebraMap (MvPolynomial (Fin 2) (MonoidAlgebra ℤ P)) _ (1 + X i) := by
    simp [AmbientField.var]
  rw [this]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h => ?_
  have := congrArg (MvPolynomial.eval (0 : Fin 2 → MonoidAlgebra ℤ P)) h
  simp at this

/-- The `A₂` exchange polynomials `1 + x_{1-i}` on `𝕋_{2,2}`. The one instance of (3.2),
`s₁ —1→ s₂` with `i = 0`, reads `1 + x₁ = x₁ · (1 + x₁⁻¹)`, so `C = x₁`. -/
noncomputable def a₂Data : ex₂.ExchangeData P where
  poly _ i := 1 + X (1 - i)
  poly_eq _ _ _ _ := rfl
  nonneg _ i α g := by
    rw [coeff_add, MonoidAlgebra.coeff_add]
    exact add_nonneg (one_coeff_nonneg α g) (X_coeff_nonneg _ α g)
  ne_zero _ _ h := by
    have := congrArg (MvPolynomial.eval (0 : Fin 2 → MonoidAlgebra ℤ P)) h
    simp at this
  degreeOf_self _ j := Nat.le_zero.1 <| (degreeOf_add_le _ _ _).trans <| by
    rw [degreeOf_one, degreeOf_X]; fin_cases j <;> simp
  not_X_dvd _ _ _ := fun ⟨q, hq⟩ => by
    have := congrArg (MvPolynomial.eval (0 : Fin 2 → MonoidAlgebra ℤ P)) hq
    simp at this
  laurent _ _ _ _ := (X 1, 0)
  laurent_nonneg _ _ _ _ α g := X_coeff_nonneg _ α g
  spine_rel k h i hi := by
    obtain rfl : k = 0 := Fin.ext (by omega)
    obtain rfl : i = 0 := by
      fin_cases i
      · rfl
      · exact absurd rfl hi
    have h1 := var_ne_zero P 1
    simp [ex₂]
    field_simp
    ring

/-- Instance with `m = 2`, where (3.2) has an instance: the `A₂` data on `𝕋_{2,2}`. -/
theorem exchangeData_two_nonempty : Nonempty (ex₂.ExchangeData P) :=
  ⟨a₂Data P⟩

/-- Test (`A₂` pentagon): the cluster at `t_head` of `𝕋_{2,2}` has `x₀(t_head) = (1 + x₀)/x₁`. -/
theorem a₂Data_cluster_head :
    (a₂Data P).cluster (Fin.last 3) 0 = (1 + AmbientField.var 0) / AmbientField.var 1 := by
  have h0 := var_ne_zero P 0
  have h1 := var_ne_zero P 1
  have h2 := one_add_var_ne_zero P 1
  rw [show (Fin.last 3 : Fin 4) = (2 : Fin 3).succ from rfl, CaterpillarTree.ExchangeData.cluster,
    Fin.induction_succ, show (Fin.castSucc 2 : Fin 4) = (1 : Fin 3).succ from rfl,
    Fin.induction_succ, show (Fin.castSucc 1 : Fin 4) = (0 : Fin 3).succ from rfl,
    Fin.induction_succ, show (Fin.castSucc 0 : Fin 4) = 0 from rfl]
  simp [Fin.induction_zero, CaterpillarTree.ExchangeData.pathPoly, a₂Data, ex₂]
  field_simp
  ring

end ExchangeData

/-- The coefficients of the polynomials at `t_base` lie in the ground ring `A`. -/
theorem poly_coeff_mem_groundRing {I P : Type*} [DecidableEq I] [CommGroup P]
    [IsDomain (MonoidAlgebra ℤ P)] {m : ℕ} {c : CaterpillarTree I m} (E : c.ExchangeData P)
    (i : I) (α : I →₀ ℕ) : (E.poly ⟨0, c.one_le⟩ i).coeff α ∈ E.groundRing := by
  by_cases h : (E.poly ⟨0, c.one_le⟩ i).coeff α = 0
  · rw [h]; exact zero_mem _
  · exact Subring.subset_closure (Or.inl (Set.mem_iUnion.2 ⟨i, coeff_mem_coeffs α h⟩))

/-- `𝕋_{4,8}` of Figure 2 (`n = 4`, `m = 8`) in `𝕋_4`, along the path labelled `0, 1, 2, 3, 0, 1, 2,
3, 0` from `t_tail = t₀`; the spine is `s₁ = [0], …, s₈` and the head is the ninth step.
See more: Fomin–Zelevinsky, Cluster algebras I, §3, unnumbered, Figure 2 (printed p. 9). -/
def caterpillar48 : CaterpillarTree (Fin 4) 8 where
  tail := RegularTree.root
  label := ![0, 1, 2, 3, 0, 1, 2, 3, 0]
  label_ne l := by fin_cases l <;> decide
  one_le := by norm_num

/-- The head of `𝕋_{4,8}` is the reduced word of the nine path labels. -/
theorem caterpillar48_head : caterpillar48.head.1 = [0, 3, 2, 1, 0, 3, 2, 1, 0] := by decide

/-- `t_tail` of `𝕋_{4,8}` is not on the spine. -/
theorem caterpillar48_tail_not_mem_spine : caterpillar48.tail ∉ caterpillar48.spine := by
  rintro ⟨k, hk⟩
  have := congrArg Subtype.val hk
  fin_cases k <;> revert this <;> decide

/-- The `A₂` exchange data on `𝕋_{2,2}` over the concrete coefficient group `Q = Trop(b, c)`:
`P = 1 + x_{1-i}` on every `i`-edge, `C = x₁` on the one instance of (3.2).
See more: Fomin–Zelevinsky, Cluster algebras I, §3, conditions (3.1)-(3.2) (printed p. 10), with
the polynomials of Example 2.5. -/
noncomputable def a₂DataTrop : ex₂.ExchangeData Q := a₂Data Q

/-- Theorem 3.2 in the model: `x₀(t_head) = (1 + x₀) / x₁` is a Laurent polynomial in
`x(t_tail)`. -/
theorem a₂DataTrop_cluster_head :
    a₂DataTrop.cluster (Fin.last 3) 0 = (1 + AmbientField.var 0) / AmbientField.var 1 :=
  a₂Data_cluster_head Q

/-- The data are not the constant data: the polynomial on the `0`-edge at `s₁` is `1 + x₁ ≠ 1`. -/
theorem a₂DataTrop_poly_ne_one : a₂DataTrop.poly 0 0 ≠ 1 := fun h => by
  have := congrArg (MvPolynomial.eval (fun _ => (1 : MonoidAlgebra ℤ Q))) h
  simp [a₂DataTrop, a₂Data] at this

/-- Agreement of Mathlib's support with the source's `S(L)`: for a Laurent polynomial
`L : R[ℤ^I]`, a finite set `S ⊆ ℤ^I` is `Finsupp.support (AddMonoidAlgebra.coeff L)` exactly when
`L = Σ_{α ∈ S} u_α x^α` with every coefficient `u_α` nonzero (here
`AddMonoidAlgebra.single α r` is the term `r x^α`).
See more: Fomin–Zelevinsky, Cluster algebras I, p. 11, unnumbered.
Catalogue: qt-def-support-of-a-laurent-polynomial. -/
theorem laurentPolynomial_support_agreement {R I : Type*} [Semiring R]
    (L : AddMonoidAlgebra R (I →₀ ℤ)) (S : Finset (I →₀ ℤ)) :
    Finsupp.support (AddMonoidAlgebra.coeff L) = S ↔
      ∃ u : (I →₀ ℤ) → R, (∀ α ∈ S, u α ≠ 0) ∧
        L = ∑ α ∈ S, AddMonoidAlgebra.single α (u α) := by
  constructor
  · rintro rfl
    refine ⟨AddMonoidAlgebra.coeff L, fun α hα => Finsupp.mem_support_iff.mp hα, ?_⟩
    apply AddMonoidAlgebra.coeff_injective
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single]
    exact (Finsupp.sum_single (AddMonoidAlgebra.coeff L)).symm
  · rintro ⟨u, hu, rfl⟩
    classical
    ext α
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => hu α h⟩
    · simp [h]

end ClusterAlgebra.GeometricSanity

open MvPolynomial ClusterAlgebra ClusterAlgebra.GeometricSanity

namespace ClusterAlgebraGeometricFallback

variable (P : Type*) [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)]

/-- On `𝕋_{2,2}`: `1 + x₁` on the `0`-edge at `s₂`, and `1` on every other edge. The polynomial
on the `0`-edge depends on the spine vertex, so `pathPoly` reads `s₂` and not `s₁`. -/
noncomputable def stepData : ex₂.ExchangeData P where
  poly k i := if k = 1 ∧ i = 0 then 1 + X 1 else 1
  poly_eq k k' i h := by
    fin_cases k <;> fin_cases k' <;> fin_cases i <;> first | rfl | exact absurd (congrArg Subtype.val h) (by decide)
  nonneg k i α g := by
    split_ifs
    · rw [coeff_add, MonoidAlgebra.coeff_add]
      exact add_nonneg (one_coeff_nonneg α g) (X_coeff_nonneg _ α g)
    · exact one_coeff_nonneg α g
  ne_zero k i h := by
    split_ifs at h
    · have := congrArg (MvPolynomial.eval (0 : Fin 2 → MonoidAlgebra ℤ P)) h
      simp at this
    · exact one_ne_zero h
  degreeOf_self k j := by
    split_ifs with hk
    · obtain ⟨-, rfl⟩ := hk
      exact Nat.le_zero.1 <| (degreeOf_add_le _ _ _).trans <| by
        rw [degreeOf_one, degreeOf_X]; simp
    · exact degreeOf_one j
  not_X_dvd k i j := fun ⟨q, hq⟩ => by
    have := congrArg (MvPolynomial.eval (0 : Fin 2 → MonoidAlgebra ℤ P)) hq
    split_ifs at this <;> simp at this
  laurent _ _ _ _ := (1 + X 1, 0)
  laurent_nonneg _ _ _ _ α g := by
    rw [coeff_add, MonoidAlgebra.coeff_add]
    exact add_nonneg (one_coeff_nonneg α g) (X_coeff_nonneg _ α g)
  spine_rel k h i hi := by
    obtain rfl : k = 0 := Fin.ext (by omega)
    obtain rfl : i = 0 := by
      fin_cases i
      · rfl
      · exact absurd rfl hi
    simp

/-- Test (`pathPoly`, guard `1 ≤ m`): on `𝕋_{2,2}` the edge `s₂ —0— t_head` carries the
polynomial at `s₂`, `1 + x₁`, which differs from the fallback value at `s₁`, `1`. -/
theorem pathPoly_last_ne_fallback :
    (stepData P).pathPoly (Fin.last 2) = 1 + X 1 ∧
      (stepData P).pathPoly (Fin.last 2) ≠ (stepData P).poly ⟨0, ex₂.one_le⟩ (ex₂.label 2) := by
  have h : (stepData P).pathPoly (Fin.last 2) = 1 + X 1 := by
    simp [CaterpillarTree.ExchangeData.pathPoly, stepData, ex₂]
  have e : (stepData P).poly ⟨0, ex₂.one_le⟩ (ex₂.label 2) = 1 := by
    show (if (⟨0, ex₂.one_le⟩ : Fin 2) = 1 ∧ ex₂.label 2 = 0 then
      (1 + X 1 : MvPolynomial (Fin 2) (MonoidAlgebra ℤ P)) else 1) = 1
    exact if_neg (by decide)
  refine ⟨h, ?_⟩
  rw [h, e]
  intro h'
  simp at h'

/-- Test (`cluster`, guard `x_{k_l} ≠ 0`): for the `A₂` data the cluster at `t_head` has
`x₀(t_head) = (1 + x₀)/x₁`, which differs from the fallback value `0`. -/
theorem a₂Data_cluster_head_ne_fallback :
    (a₂Data P).cluster (Fin.last 3) 0 = (1 + AmbientField.var 0) / AmbientField.var 1 ∧
      (a₂Data P).cluster (Fin.last 3) 0 ≠ 0 := by
  refine ⟨a₂Data_cluster_head P, ?_⟩
  rw [a₂Data_cluster_head P]
  exact div_ne_zero (one_add_var_ne_zero P 0) (var_ne_zero P 1)

/-- Test (`ExchangeData.mk`, guard `x_j ≠ 0`): in the one instance of (3.2) for the `A₂` data,
`P|_{x₁ ← Q₀/x₁}` with `P = 1 + x₁`, `Q₀ = 1` is `1 + 1/x₁`; the fallback substitution `x₁ ← 0`
gives `1`. -/
theorem a₂Data_spine_subst_ne_fallback :
    let x := AmbientField.var (P := P) (I := Fin 2)
    aeval (Function.update x 1 (aeval (Function.update x 0 0) ((a₂Data P).poly 0 1) / x 1))
        ((a₂Data P).poly 0 0) = 1 + 1 / x 1 ∧
      aeval (Function.update x 1 0) ((a₂Data P).poly 0 0) = 1 ∧ 1 + 1 / x 1 ≠ 1 := by
  intro x
  refine ⟨?_, ?_, ?_⟩
  · simp [a₂Data]
  · simp [a₂Data]
  · simpa using var_ne_zero P 1

end ClusterAlgebraGeometricFallback
