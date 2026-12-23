import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Classical
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.SeriesValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.TopValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Vanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A combination of loops that pairs to zero has zero traces at `A = -1`

If a combination of loop words pairs to zero, at `A = -1 + h` and to every order, with the words of
squares among the strands, then the combination of the products over the loops of minus traces
vanishes on all tuples of matrices of determinant one.

The leading part of the values of the loops is evaluated: the first-order means are triangular,
and their exponentials give every tuple of triangular exponentials.

## Main results

* `Canon.LoopOperator.traceCombination_eq_zero_of_squarePairing`.
-/

noncomputable section

open Matrix Finset PowerSeries Filter
open scoped Matrix.Norms.L2Operator Topology ComplexConjugate

namespace Canon.LoopOperator

variable {g : ℕ}

/-- The traceless upper triangular matrix with the given first row. -/
def upperMatrix (κ : ℝ) (q : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun
    | true, true => κ
    | true, false => q
    | false, true => 0
    | false, false => -κ

/-- The first-order part of the operator of a crossing, as a table. -/
def strandRate (o : Bool) (x y : Bool × Bool) : ℂ :=
  if x = y then (if o then -1 else 1) * (if x.1 = x.2 then 1 else -1)
  else if o then (if x = (false, true) ∧ y = (true, false) then -4 else 0)
  else (if x = (true, false) ∧ y = (false, true) then 4 else 0)

/-- The first-order part of the operator of a crossing. -/
theorem strandLetters_coeff_one (o : Bool) (x y : Bool × Bool) :
    coeff 1 (strandLetters seriesParameter o x y) = strandRate o x y := by
  have h1 : coeff 1 (seriesParameter : ℂ⟦X⟧) = 1 := by simp [coe_seriesParameter, coeff_one]
  have h0 : constantCoeff (seriesParameter : ℂ⟦X⟧) = -1 := by simp [coe_seriesParameter]
  have g0 : constantCoeff (↑seriesParameter⁻¹ : ℂ⟦X⟧) = -1 := by
    have h := congrArg constantCoeff seriesParameter.inv_mul
    rw [map_mul, h0, map_one] at h
    linear_combination -h
  have g1 : coeff 1 (↑seriesParameter⁻¹ : ℂ⟦X⟧) = -1 := by
    have h := congrArg (coeff 1) seriesParameter.inv_mul
    rw [coeff_one_mul, h1, h0, g0, coeff_one, if_neg one_ne_zero] at h
    linear_combination -h
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  cases o <;> cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [strandRate, strandLetters, crossingLetters, swapLetters, cupVector, Matrix.mul_apply,
      Fintype.sum_prod_type, coeff_one_mul, h0, h1, g0, g1] <;>
    norm_num

/-- The first-order mean as a sum over the letters of the strand. -/
theorem kindRate_apply (v : Bool → ℂ) (o l : Bool) (i j : Bool) :
    kindRate v (o, l) i j = ∑ p : Bool, ∑ q : Bool, conj (v p) * v q *
      strandRate o (if l then (i, p) else (p, i)) (if l then (j, q) else (q, j)) := by
  simp only [kindRate, kindMean, Matrix.map_apply, Matrix.of_apply, map_sum, coeff_C_mul]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  congr 1
  · cases p <;> cases q <;> simp [expectation, Matrix.mulVec, dotProduct, Matrix.single]
  · cases l
    · exact strandLetters_coeff_one o (p, i) (q, j)
    · exact strandLetters_coeff_one o (i, p) (j, q)

/-- The first-order means: triangular, and opposite or adjoint to one another. -/
theorem kindRate_eq {v : Bool → ℂ} :
    kindRate v (false, true) = upperMatrix (Complex.normSq (v true) - Complex.normSq (v false))
        (4 * (conj (v false) * v true)) ∧
      kindRate v (true, true) = -(kindRate v (false, true))ᴴ ∧
      kindRate v (true, false) = -kindRate v (false, true) := by
  -- the means enter only through the table, so they are generalized
  suffices H : ∀ K : Bool × Bool → Matrix Bool Bool ℂ,
      (∀ o l i j, K (o, l) i j = ∑ p : Bool, ∑ q : Bool, conj (v p) * v q *
        strandRate o (if l then (i, p) else (p, i)) (if l then (j, q) else (q, j))) →
      K (false, true) = upperMatrix (Complex.normSq (v true) - Complex.normSq (v false))
          (4 * (conj (v false) * v true)) ∧
        K (true, true) = -(K (false, true))ᴴ ∧ K (true, false) = -K (false, true) from
    H (kindRate v) (kindRate_apply v)
  intro K hK
  refine ⟨?_, ?_, ?_⟩ <;>
    ext i j <;> cases i <;> cases j <;>
      simp only [upperMatrix, Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        hK] <;>
      simp [strandRate, Complex.normSq_eq_conj_mul_self] <;>
      ring

/-- The exponential of a traceless triangular matrix. -/
theorem exp_upperMatrix (κ : ℝ) (hκ : κ ≠ 0) (q : ℂ) :
    NormedSpace.exp (upperMatrix κ q) = Matrix.of fun
      | true, true => Complex.exp κ
      | true, false => q / (2 * κ) * (Complex.exp κ - Complex.exp (-κ))
      | false, true => 0
      | false, false => Complex.exp (-κ) := by
  set P : Matrix Bool Bool ℂ := Matrix.of fun
    | true, true => 1
    | true, false => -q / (2 * κ)
    | false, true => 0
    | false, false => 1
  set Q : Matrix Bool Bool ℂ := Matrix.of fun
    | true, true => 1
    | true, false => q / (2 * κ)
    | false, true => 0
    | false, false => 1
  have hPQ : P * Q = 1 := by
    ext i j; cases i <;> cases j <;> simp [P, Q, Matrix.mul_apply] <;> ring
  set D : Bool → ℂ := fun b => if b then (κ : ℂ) else -κ
  set u : (Matrix Bool Bool ℂ)ˣ := ⟨P, Q, hPQ, mul_eq_one_comm.1 hPQ⟩
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have e : upperMatrix κ q = P * diagonal D * Q := by
    ext i j
    cases i <;> cases j <;> simp [P, Q, D, upperMatrix, Matrix.mul_apply] <;> field_simp <;> ring
  rw [e, show P * diagonal D * Q = u * diagonal D * ↑u⁻¹ from rfl, Matrix.exp_units_conj,
    Matrix.exp_diagonal]
  ext i j
  have hexp : ∀ b, NormedSpace.exp D b = Complex.exp (D b) := fun b => by
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  cases i <;> cases j <;> simp [u, P, Q, D, hexp, Matrix.mul_apply] <;> ring

/-- For real parameters with first one other than zero the triangular matrices are exponentials
of a positive multiple of the first-order means of some state. -/
theorem exists_state (z x y : ℝ) (hz : z ≠ 0) : ∃ (r : ℝ) (v : Bool → ℂ), 0 < r ∧
    star v ⬝ᵥ v = 1 ∧
      NormedSpace.exp (r • kindRate v (false, true)) = triangle ((z : ℂ), (x : ℂ), (y : ℂ)) ∧
      NormedSpace.exp (-(r • kindRate v (false, true))) =
        triangleInv ((z : ℂ), (x : ℂ), (y : ℂ)) := by
  set q : ℂ := 2 * z * Complex.exp (-z) * (x + Complex.I * y) /
    (Complex.exp (-z) - Complex.exp z)
  set r := Real.sqrt (z ^ 2 + Complex.normSq q / 4) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz)
      (div_nonneg (Complex.normSq_nonneg q) (by norm_num)))
  have hr2 : r ^ 2 = z ^ 2 + Complex.normSq q / 4 :=
    Real.sq_sqrt (by have := Complex.normSq_nonneg q; positivity)
  have hzr : |z| ≤ r := Real.abs_le_sqrt (by linarith [Complex.normSq_nonneg q])
  obtain ⟨v, hv, hc, hq⟩ : ∃ v : Bool → ℂ, star v ⬝ᵥ v = 1 ∧
      r * (Complex.normSq (v true) - Complex.normSq (v false)) = -z ∧
      (r : ℂ) * (4 * (conj (v false) * v true)) = q := by
    rcases eq_or_lt_of_le ((le_abs_self z).trans hzr) with h | h
    · refine ⟨fun b => if b then 0 else 1, by simp [dotProduct], by simp [h], ?_⟩
      have : Complex.normSq q = 0 := by rw [← h] at hr2; linarith
      simp [Complex.normSq_eq_zero.1 this]
    · set a := Real.sqrt ((1 - z / r) / 2) with ha
      have ha0 : 0 < a := Real.sqrt_pos.2 (by
        have : z / r < 1 := by rwa [div_lt_one hr0]
        linarith)
      have ha2 : a ^ 2 = (1 - z / r) / 2 := Real.sq_sqrt (by
        have : z / r < 1 := by rwa [div_lt_one hr0]
        linarith)
      set b : ℂ := conj q / (4 * r * a)
      have hb : Complex.normSq b = (1 + z / r) / 2 := by
        have e : Complex.normSq b = Complex.normSq q / (16 * r ^ 2 * a ^ 2) := by
          simp only [b, map_div₀, map_mul, Complex.normSq_conj, Complex.normSq_ofReal,
            Complex.normSq_ofNat]
          ring
        rw [e, ha2, show Complex.normSq q = 4 * (r ^ 2 - z ^ 2) by linarith]
        have : r - z ≠ 0 := by linarith
        field_simp
        ring
      have hna : Complex.normSq (a : ℂ) = (1 - z / r) / 2 := by
        rw [Complex.normSq_ofReal, ← ha2]; ring
      refine ⟨fun i => if i then (a : ℂ) else b, ?_, ?_, ?_⟩
      · have : conj b * b + conj (a : ℂ) * (a : ℂ) = 1 := by
          rw [← Complex.normSq_eq_conj_mul_self,
            ← Complex.normSq_eq_conj_mul_self, hb, hna]
          push_cast
          ring
        simpa [dotProduct, add_comm] using this
      · simp only [if_true, Bool.false_eq_true, if_false, hb, hna]
        field_simp
        ring
      · simp only [if_true, Bool.false_eq_true, if_false, b, map_div₀, map_mul, map_ofNat,
          Complex.conj_conj, Complex.conj_ofReal]
        have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
        have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
        field_simp
  refine ⟨r, v, hr0, hv, ?_⟩
  have e : r • kindRate v (false, true) = upperMatrix (-z) q := by
    rw [kindRate_eq.1]
    ext i j
    cases i <;> cases j <;>
      simp [upperMatrix, ← hq, ← hc, Complex.real_smul] <;> ring
  have e' : -upperMatrix (-z) q = upperMatrix z (-q) := by
    ext i j; cases i <;> cases j <;> simp [upperMatrix]
  have hne : Complex.exp (-z) - Complex.exp z ≠ 0 := by
    rw [sub_ne_zero, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Ne,
      Complex.ofReal_inj, Real.exp_eq_exp]
    exact fun h => hz (by linarith)
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  rw [e, e', exp_upperMatrix _ (neg_ne_zero.2 hz), exp_upperMatrix _ hz]
  constructor <;>
    ext i j <;> cases i <;> cases j <;> simp [triangle, triangleInv, q] <;> field_simp <;> ring

/-- The matrices of the holes from exponents. -/
def exponentHole (X : Fin g → Matrix Bool Bool ℂ) (e : Fin g) : Matrix Bool Bool ℂ :=
  (((List.finRange g).take e).map fun i => NormedSpace.exp (X i)).prod *
    (NormedSpace.exp (-(X e)ᴴ) * NormedSpace.exp (-X e)) *
    (((List.finRange g).take e).reverse.map fun i => NormedSpace.exp (-X i)).prod

/-- The series of a trace is the trace of the series. -/
theorem trace_eq_mk (M : Matrix Bool Bool ℂ⟦X⟧) : M.trace = PowerSeries.mk fun d =>
    (Matrix.traceLinearMap Bool ℝ ℂ).toContinuousLinearMap (coeff d (matrixSeries Bool ℂ M)) :=
  PowerSeries.ext fun d => by simp [Matrix.trace, coeff_matrixSeries]

/-- What a loop picks up at a hole, evaluated. -/
theorem hasValue_holeExp (K : Fin g → ℕ) (v : Fin g → Bool → ℂ) (t : ℝ) (e : Fin g) :
    HasValue (matrixSeries Bool ℂ (holeExp K v e)) t
      (exponentHole (fun i => (t * K i) • kindRate (v i) (false, true)) e) := by
  have hk : ∀ (i : Fin g) (x : Bool × Bool),
      HasValue (matrixSeries Bool ℂ (kindExp (v i) x (K i))) t
        (NormedSpace.exp ((t * K i) • kindRate (v i) x)) := fun i x => by
    have h := hasValue_expSeries t ((K i : ℝ) • kindRate (v i) x)
    rw [smul_smul] at h
    convert h using 1
    refine PowerSeries.ext fun d => Matrix.ext fun a b => ?_
    simp [kindExp, coeff_matrixSeries]
  have hL : ∀ (x : Bool × Bool) (L : List (Fin g)),
      HasValue (matrixSeries Bool ℂ (bundlesExp K v x L)) t
        (L.map fun i => NormedSpace.exp ((t * K i) • kindRate (v i) x)).prod := fun x L => by
    rw [bundlesExp, map_list_prod, List.map_map]
    exact HasValue.list_prod fun i _ => hk i x
  have h := ((hL (false, true) ((List.finRange g).take e)).mul (hk e (true, true))).mul
    (hL (true, false) ((List.finRange g).take e ++ [e]).reverse)
  rw [← map_mul, ← map_mul] at h
  convert h using 1
  · rfl
  simp only [exponentHole, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.map_cons, List.prod_cons,
    kindRate_eq.2.1, kindRate_eq.2.2, smul_neg, Matrix.conjTranspose_smul, star_trivial]
  simp only [mul_assoc]

variable {J : Type} [Fintype J] (k : J → ℕ) (S : ∀ j, Fin (k j) → Finset (Fin g)) (c₀ : J → ℂ)

/-- Pairing to zero to every order gives zero traces at the exponents of whole strand numbers. -/
theorem traceCombination_exponentHole_eq_zero (hg : 0 < g)
    (h : ∀ M : ℕ, ∃ (I : Type) (_ : Fintype I) (k' : I → ℕ)
      (S' : ∀ i, Fin (k' i) → Finset (Fin g)) (c : J → ℂ⟦X⟧) (c' : I → ℂ⟦X⟧),
      (∀ j, constantCoeff (c j) = c₀ j) ∧ (∀ i, constantCoeff (c' i) = 0) ∧
        ∀ n l hl, 2 ≤ ∑ i, n i → PowerSeries.X ^ M ∣
          ∑ j, c j * squarePairing (S j) n l hl + ∑ i, c' i * squarePairing (S' i) n l hl)
    (K : Fin g → ℕ) (hK : ∀ e, 1 ≤ K e) (v : Fin g → Bool → ℂ)
    (hv : ∀ e, star (v e) ⬝ᵥ v e = 1) (t : ℝ) :
    traceCombination k S c₀
      (exponentHole fun i => (t * K i) • kindRate (v i) (false, true)) = 0 := by
  set G : J → ℂ⟦X⟧ := fun j =>
    ∏ b, -(((List.finRange g).filter fun e => e ∈ S j b).map (holeExp K v)).prod.trace
  have hG0 : ∑ j, C (c₀ j) * G j = 0 := by
    refine PowerSeries.ext fun d => ?_
    obtain ⟨M₀, hM₀⟩ := exists_forall_coeff_sum_loopValue_eq_zero (g := g) d
    obtain ⟨I, hI, k', S', c, c', hc, hc', hdvd⟩ := h M₀
    have hvan := hM₀ (J ⊕ I) (Sum.elim k k')
      (fun x => Sum.rec (motive := fun x => Fin (Sum.elim k k' x) → Finset (Fin g)) S S' x)
      (Sum.elim c c') M₀ le_rfl
      (fun n l hl h2 => by simpa [Fintype.sum_sum_type] using hdvd n l hl h2) v hv
    have hT := (HasTop.sum univ fun j _ =>
        (HasTop.const (c j)).mul (hasTop_loopValue (S j) K v hv)).add
      (HasTop.sum univ fun i _ => (HasTop.const (c' i)).mul (hasTop_loopValue (S' i) K v hv))
    simp only [hc, hc', map_zero, zero_mul, sum_const_zero, add_zero] at hT
    rw [map_zero]
    refine tendsto_nhds_unique (hT d) (Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop 2] with m hm
    have h2 : 2 ≤ ∑ e, K e * m := by
      refine le_trans ?_ (single_le_sum (f := fun e => K e * m) (fun _ _ => Nat.zero_le _)
        (mem_univ (⟨0, hg⟩ : Fin g)))
      exact le_trans hm (Nat.le_mul_of_pos_left m (hK _))
    have h0 := hvan (fun e => K e * m) h2
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h0
    rw [h0, smul_zero]
  have hval : HasValue (∑ j, C (c₀ j) * G j) t (traceCombination k S c₀
      (exponentHole fun i => (t * K i) • kindRate (v i) (false, true))) := by
    refine HasValue.sum univ fun j _ => (HasValue.const t (c₀ j)).mul
      (HasValue.finset_prod univ fun b _ => ?_)
    have hp := (HasValue.list_prod (l := (List.finRange g).filter fun e => e ∈ S j b)
      fun e _ => hasValue_holeExp K v t e).map
        (Matrix.traceLinearMap Bool ℝ ℂ).toContinuousLinearMap
    rw [show (fun e => matrixSeries Bool ℂ (holeExp K v e)) = matrixSeries Bool ℂ ∘ holeExp K v
      from rfl, ← List.map_map, ← map_list_prod, ← trace_eq_mk] at hp
    simpa using (HasValue.const t (-1 : ℂ)).mul hp
  rw [hG0] at hval
  exact hval.unique (by simpa using HasValue.const t (0 : ℂ))

/-- A combination of loops that pairs to zero to every order with all words of squares among the
strands has zero traces on all tuples of matrices of determinant one. -/
theorem traceCombination_eq_zero_of_squarePairing (hg : 0 < g)
    (h : ∀ M : ℕ, ∃ (I : Type) (_ : Fintype I) (k' : I → ℕ)
      (S' : ∀ i, Fin (k' i) → Finset (Fin g)) (c : J → ℂ⟦X⟧) (c' : I → ℂ⟦X⟧),
      (∀ j, constantCoeff (c j) = c₀ j) ∧ (∀ i, constantCoeff (c' i) = 0) ∧
        ∀ n l hl, 2 ≤ ∑ i, n i → PowerSeries.X ^ M ∣
          ∑ j, c j * squarePairing (S j) n l hl + ∑ i, c' i * squarePairing (S' i) n l hl)
    (M : Fin g → Matrix Bool Bool ℂ) (hM : ∀ e, (M e).det = 1) :
    traceCombination k S c₀ M = 0 := by
  refine traceCombination_eq_zero k S c₀ (fun w => ?_) M hM
  have hgood : ∀ w : Fin g → ℝ × ℝ × ℝ, (∀ e, (w e).1 ≠ 0) → traceCombination k S c₀
      (holeMatrix fun e => ((w e).1, (w e).2.1, (w e).2.2)) = 0 := by
    intro w hw
    choose r v hr hv he he' using fun e => exists_state (w e).1 (w e).2.1 (w e).2.2 (hw e)
    set F : (Fin g → ℝ) → ℂ := fun s =>
      traceCombination k S c₀ (exponentHole fun i => s i • kindRate (v i) (false, true))
    have hexp : Continuous (NormedSpace.exp : Matrix Bool Bool ℂ → Matrix Bool Bool ℂ) := by
      let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix Bool Bool ℂ)
      exact NormedSpace.exp_continuous
    have hX : ∀ i, Continuous fun s : Fin g → ℝ => s i • kindRate (v i) (false, true) :=
      fun i => (continuous_apply i).smul continuous_const
    have hH : ∀ e, Continuous fun s : Fin g → ℝ =>
        exponentHole (fun i => s i • kindRate (v i) (false, true)) e := fun e =>
      ((continuous_list_prod _ fun i _ => hexp.comp (hX i)).mul
        ((hexp.comp (hX e).matrix_conjTranspose.neg).mul (hexp.comp (hX e).neg))).mul
          (continuous_list_prod _ fun i _ => hexp.comp (hX i).neg)
    have hF : Continuous F :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetProd _ fun b _ =>
        (continuous_list_prod _ fun e _ => hH e).matrix_trace.neg)
    have hlim : Tendsto (fun m : ℕ => fun i => (m : ℝ)⁻¹ * ⌈r i * m⌉₊) atTop (𝓝 r) :=
      tendsto_pi_nhds.2 fun i => by
        simpa [div_eq_inv_mul, Function.comp_def] using
          (tendsto_nat_ceil_mul_div_atTop (hr i).le).comp tendsto_natCast_atTop_atTop
    have hzero : F r = 0 := by
      refine tendsto_nhds_unique ((hF.tendsto r).comp hlim) (Tendsto.congr' ?_ tendsto_const_nhds)
      filter_upwards [eventually_gt_atTop 0] with m hm
      exact (traceCombination_exponentHole_eq_zero k S c₀ hg h (fun i => ⌈r i * m⌉₊)
        (fun i => Nat.ceil_pos.2 (mul_pos (hr i) (by exact_mod_cast hm))) v hv
        (m : ℝ)⁻¹).symm
    refine Eq.trans (congrArg _ (funext fun e => ?_)) hzero
    simp only [holeMatrix, exponentHole, he, he']
    refine congrArg (· * _) (congrArg (_ * ·) ?_)
    rw [← Matrix.conjTranspose_neg, Matrix.exp_conjTranspose, he']
    have hexp : Complex.exp ((w e).1 : ℂ) * Complex.exp (-(w e).1 : ℂ) = 1 := by
      simp [← Complex.exp_add]
    ext i j
    cases i <;> cases j <;>
      simp [core, triangleInv, Matrix.mul_apply, ← Complex.exp_conj] <;> grind [Complex.I_sq]
  set G : ℝ → ℂ := fun ε => traceCombination k S c₀
    (holeMatrix fun e => ((((w e).1 + ε : ℝ) : ℂ), ((w e).2.1 : ℂ), ((w e).2.2 : ℂ)))
  have hG : Continuous G :=
    (differentiable_traceCombination k S c₀ (F := fun w => holeMatrix w)
      (differentiable_holeMatrix (g := g))).continuous.comp (by fun_prop)
  have hev : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ∀ e, (w e).1 + ε ≠ 0 := eventually_all.2 fun e => by
    rcases eq_or_ne (w e).1 0 with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa [h0] using hε
    · exact ((continuous_const.add continuous_id).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds |>.eventually_ne (by simpa using h0)
  have hlim := tendsto_nhds_unique ((hG.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hev.mono fun ε hε =>
      (hgood (fun e => ((w e).1 + ε, (w e).2.1, (w e).2.2)) hε).symm) :
      Tendsto G (𝓝[≠] 0) (𝓝 0))
  simpa [G] using hlim

end Canon.LoopOperator
