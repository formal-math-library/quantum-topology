import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Tuples from triangular exponentials determine a combination of traces

From a triangular exponential `U` at each hole come the conjugates of `(U Uᴴ)⁻¹` by the product
of the exponentials of the earlier holes. These tuples are a real form of the tuples of matrices
of determinant one: a combination of products of traces that vanishes on them vanishes on all.

## Main definitions

* `Canon.LoopOperator.traceCombination`: a combination of products over loops of minus traces;
* `Canon.LoopOperator.holeMatrix`: the tuples.

## Main results

* `Canon.LoopOperator.traceCombination_eq_zero`.
-/

noncomputable section

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator Topology ComplexConjugate

namespace Canon.LoopOperator

variable {g : ℕ} {J : Type*} [Fintype J] (k : J → ℕ) (S : ∀ j, Fin (k j) → Finset (Fin g))
  (c : J → ℂ)

/-- A combination of products over loops of minus the traces of the products along them. -/
def traceCombination (M : Fin g → Matrix Bool Bool ℂ) : ℂ :=
  ∑ j, c j * ∏ b, -(((List.finRange g).filter fun e => e ∈ S j b).map M).prod.trace

/-- A product of a list of differentiable families is differentiable. -/
theorem differentiable_list_prod {E A ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedRing A] [NormedAlgebra ℂ A] {F : ι → E → A} :
    ∀ l : List ι, (∀ i ∈ l, Differentiable ℂ (F i)) →
      Differentiable ℂ fun w => (l.map fun i => F i w).prod
  | [], _ => by simp
  | i :: l, h => by
    simpa using (h i (by simp)).fun_mul (differentiable_list_prod l fun m hm => h m (by simp [hm]))

/-- An entry depends differentiably on the matrix. -/
theorem differentiable_entry (i j : Bool) :
    Differentiable ℂ fun M : Matrix Bool Bool ℂ => M i j :=
  (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiable

/-- The combination is differentiable in a differentiable family. -/
theorem differentiable_traceCombination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Fin g → Matrix Bool Bool ℂ} (hF : ∀ e, Differentiable ℂ fun w => F w e) :
    Differentiable ℂ fun w => traceCombination k S c (F w) := by
  simp only [traceCombination, Matrix.trace, Matrix.diag_apply]
  have hb : ∀ (j : J) (b : Fin (k j)), Differentiable ℂ fun w =>
      -∑ i, (((List.finRange g).filter fun e => e ∈ S j b).map (F w)).prod i i := fun j b =>
    (Differentiable.fun_sum fun i _ => (differentiable_entry i i).comp
      (differentiable_list_prod _ fun e _ => hF e)).fun_neg
  refine Differentiable.fun_sum fun j _ => (differentiable_const (c j)).fun_mul ?_
  simpa [Finset.prod_fn] using Finset.prod_induction _ (Differentiable ℂ)
    (fun _ _ ha hb' => ha.mul hb') (differentiable_const (1 : ℂ)) fun b (_ : b ∈ univ) => hb j b

/-- Parameters of a hole: half the logarithm of the first entry, and the real and imaginary
parts of the second. -/
abbrev HoleParameter : Type := ℂ × ℂ × ℂ

/-- The triangular exponential of a hole. -/
def triangle (w : HoleParameter) : Matrix Bool Bool ℂ :=
  Matrix.of fun
    | true, true => Complex.exp (-w.1)
    | true, false => -Complex.exp (-w.1) * (w.2.1 + Complex.I * w.2.2)
    | false, true => 0
    | false, false => Complex.exp w.1

/-- The inverse of the triangular exponential. -/
def triangleInv (w : HoleParameter) : Matrix Bool Bool ℂ :=
  Matrix.of fun
    | true, true => Complex.exp w.1
    | true, false => Complex.exp (-w.1) * (w.2.1 + Complex.I * w.2.2)
    | false, true => 0
    | false, false => Complex.exp (-w.1)

/-- The central matrix of a hole, Hermitian for real parameters. -/
def core (w : HoleParameter) : Matrix Bool Bool ℂ :=
  Matrix.of fun
    | true, true => Complex.exp w.1 * Complex.exp w.1
    | true, false => w.2.1 + Complex.I * w.2.2
    | false, true => w.2.1 - Complex.I * w.2.2
    | false, false => Complex.exp (-w.1) * Complex.exp (-w.1) * (1 + w.2.1 ^ 2 + w.2.2 ^ 2)

/-- The two triangular matrices are inverse. -/
theorem triangle_mul_triangleInv (w : HoleParameter) : triangle w * triangleInv w = 1 := by
  have h : Complex.exp w.1 * Complex.exp (-w.1) = 1 := by simp [← Complex.exp_add]
  ext i j
  cases i <;> cases j <;> simp [triangle, triangleInv, Matrix.mul_apply] <;>
    grind

/-- The matrix of a hole: the central one conjugated by the triangular ones of earlier holes. -/
def holeMatrix (w : Fin g → HoleParameter) (e : Fin g) : Matrix Bool Bool ℂ :=
  (((List.finRange g).take e).map fun i => triangle (w i)).prod * core (w e) *
    (((List.finRange g).take e).reverse.map fun i => triangleInv (w i)).prod

/-- The product of triangular matrices and the reversed product of their inverses. -/
theorem prod_triangle_mul_prod_triangleInv (w : Fin g → HoleParameter) : ∀ l : List (Fin g),
    (l.map fun i => triangle (w i)).prod * (l.reverse.map fun i => triangleInv (w i)).prod = 1
  | [] => by simp
  | i :: l => by
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one]
    rw [mul_assoc, ← mul_assoc (l.map _).prod, prod_triangle_mul_prod_triangleInv w l, one_mul,
      triangle_mul_triangleInv]

/-- Differentiability of a matrix from that of its entries. -/
theorem differentiable_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Matrix Bool Bool ℂ} (h : ∀ i j, Differentiable ℂ fun w => F w i j) :
    Differentiable ℂ F := by
  have e : F = fun w => ∑ i, ∑ j, F w i j • Matrix.single i j (1 : ℂ) := funext fun w => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F w)]
    simp [Matrix.smul_single]
  rw [e]
  exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    (h i j).fun_smul (differentiable_const _)

/-- The matrices of the holes depend differentiably on the parameters. -/
theorem differentiable_holeMatrix (e : Fin g) :
    Differentiable ℂ fun w : Fin g → HoleParameter => holeMatrix w e := by
  have h : ∀ i : Fin g, Differentiable ℂ (fun w : Fin g → HoleParameter => triangle (w i)) ∧
      Differentiable ℂ (fun w : Fin g → HoleParameter => triangleInv (w i)) ∧
      Differentiable ℂ (fun w : Fin g → HoleParameter => core (w i)) := fun i => by
    refine ⟨differentiable_matrix fun a b => ?_, differentiable_matrix fun a b => ?_,
      differentiable_matrix fun a b => ?_⟩ <;>
    cases a <;> cases b <;> simp only [triangle, triangleInv, core, Matrix.of_apply] <;> fun_prop
  unfold holeMatrix
  exact ((differentiable_list_prod _ fun i _ => (h i).1).fun_mul (h e).2.2).fun_mul
    (differentiable_list_prod _ fun i _ => (h i).2.1)

/-- A combination that vanishes at real parameters vanishes at all. -/
theorem traceCombination_holeMatrix_eq_zero
    (h : ∀ w : Fin g → ℝ × ℝ × ℝ,
      traceCombination k S c (holeMatrix fun e => ((w e).1, (w e).2.1, (w e).2.2)) = 0)
    (w : Fin g → HoleParameter) : traceCombination k S c (holeMatrix w) = 0 := by
  set u : Fin g → HoleParameter := fun e => ((w e).1.re, (w e).2.1.re, (w e).2.2.re)
  set v : Fin g → HoleParameter := fun e => ((w e).1.im, (w e).2.1.im, (w e).2.2.im)
  set F : ℂ → ℂ := fun s => traceCombination k S c (holeMatrix (u + s • v))
  have hF : Differentiable ℂ F := by
    have h1 := differentiable_traceCombination k S c (F := fun w => holeMatrix w)
      (differentiable_holeMatrix (g := g))
    exact h1.comp ((differentiable_const u).fun_add (differentiable_id.fun_smul
      (differentiable_const v)))
  have hreal : ∀ r : ℝ, F r = 0 := fun r => by
    refine Eq.trans ?_ (h fun e => ((w e).1.re + r * (w e).1.im, (w e).2.1.re + r * (w e).2.1.im,
      (w e).2.2.re + r * (w e).2.2.im))
    simp only [F]
    congr 2
    funext e
    simp [u, v]
  have hfreq : ∃ᶠ s in 𝓝[≠] (0 : ℂ), F s = 0 := by
    have ht : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine Tendsto.frequently (tendsto_nhdsWithin_iff.2
      ⟨(Complex.continuous_ofReal.tendsto 0).comp ht, Eventually.of_forall fun n => ?_⟩)
      (Eventually.of_forall fun n => hreal _).frequently
    simp only [Function.comp_apply, Set.mem_compl_iff, Set.mem_singleton_iff,
      Complex.ofReal_eq_zero]
    positivity
  have hall : F = fun _ => 0 :=
    AnalyticOnNhd.eq_of_frequently_eq (fun s _ => hF.analyticAt s)
      (fun s _ => analyticAt_const) hfreq
  refine Eq.trans ?_ (congrFun hall Complex.I)
  simp only [F]
  congr 2
  funext e
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [u, v, mul_comm Complex.I, Complex.re_add_im]

/-- A combination that vanishes on the tuples at real parameters vanishes on all tuples of
matrices of determinant one. -/
theorem traceCombination_eq_zero
    (h : ∀ w : Fin g → ℝ × ℝ × ℝ,
      traceCombination k S c (holeMatrix fun e => ((w e).1, (w e).2.1, (w e).2.2)) = 0)
    (M : Fin g → Matrix Bool Bool ℂ) (hM : ∀ e, (M e).det = 1) :
    traceCombination k S c M = 0 := by
  suffices H : ∀ j ≤ g, ∀ (w : Fin g → HoleParameter) (N : Fin g → Matrix Bool Bool ℂ),
      (∀ e, (N e).det = 1) →
      traceCombination k S c
        (fun e : Fin g => if (e : ℕ) < g - j then holeMatrix w e else N e) = 0 by
    simpa using H g le_rfl 0 M hM
  intro j
  induction j with
  | zero =>
    intro _ w N _
    simpa using traceCombination_holeMatrix_eq_zero k S c h w
  | succ j ih =>
    intro hj w N hN
    have ih' := ih (by omega)
    set p : Fin g := ⟨g - (j + 1), by omega⟩
    set R := (((List.finRange g).take p).map fun i => triangle (w i)).prod
    set R' := (((List.finRange g).take p).reverse.map fun i => triangleInv (w i)).prod
    have hRR : R * R' = 1 := prod_triangle_mul_prod_triangleInv w _
    have hRR' : R' * R = 1 := mul_eq_one_comm.1 hRR
    set P := R' * N p * R
    have hP : P.det = 1 := by
      have hd := congrArg Matrix.det hRR
      rw [Matrix.det_mul, Matrix.det_one] at hd
      rw [Matrix.det_mul, Matrix.det_mul, hN, mul_one, mul_comm, hd]
    have hdet : ∀ A : Matrix Bool Bool ℂ,
        A.det = A true true * A false false - A true false * A false true := fun A => by
      rw [← Matrix.det_submatrix_equiv_self finTwoEquiv, Matrix.det_fin_two]
      simp [finTwoEquiv]
      ring
    -- the case of a first entry other than zero
    have good : ∀ A : Matrix Bool Bool ℂ, A.det = 1 → A true true ≠ 0 →
        traceCombination k S c
          (fun e : Fin g => if (e : ℕ) < g - (j + 1) then holeMatrix w e else
            if e = p then R * A * R' else N e) = 0 := by
      intro A hA ha
      set q : HoleParameter := (Complex.log (A true true) / 2,
        (A true false + A false true) / 2, (A true false - A false true) / (2 * Complex.I))
      have hq : core q = A := by
        have e1 : Complex.exp q.1 * Complex.exp q.1 = A true true := by
          rw [← Complex.exp_add, show q.1 + q.1 = Complex.log (A true true) by simp [q],
            Complex.exp_log ha]
        have e2 : Complex.exp (-q.1) * Complex.exp (-q.1) = (A true true)⁻¹ := by
          rw [← e1, Complex.exp_neg, mul_inv]
        rw [hdet] at hA
        ext a b
        cases a <;> cases b <;>
          simp only [core, Matrix.of_apply, e1, e2] <;>
          simp only [q] <;> field_simp <;> ring_nf <;> (simp [Complex.I_sq]; grind)
      refine Eq.trans ?_ (ih' (Function.update w p q) N hN)
      refine congrArg _ (funext fun e => ?_)
      have hagree : ∀ i, i ∈ (List.finRange g).take e → (e : ℕ) ≤ g - (j + 1) →
          Function.update w p q i = w i := fun i hi he => by
        refine Function.update_of_ne (fun hip => ?_) _ _
        obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.1 hi
        simp [p, Fin.ext_iff] at hip
        omega
      have hR : ∀ (f : HoleParameter → Matrix Bool Bool ℂ), (e : ℕ) ≤ g - (j + 1) →
          (((List.finRange g).take e).map fun i => f (Function.update w p q i)) =
            ((List.finRange g).take e).map fun i => f (w i) := fun f he =>
        List.map_congr_left fun i hi => by rw [hagree i hi he]
      by_cases he : (e : ℕ) < g - (j + 1)
      · rw [if_pos he, if_pos (by omega), holeMatrix, holeMatrix, List.map_reverse,
          List.map_reverse, hR _ he.le, hR _ he.le,
          Function.update_of_ne (fun hep => he.ne (congrArg Fin.val hep))]
      · rw [if_neg he]
        by_cases hep : e = p
        · subst hep
          rw [if_pos rfl, if_pos (by simp [p]; omega), holeMatrix, List.map_reverse,
            hR _ le_rfl, hR _ le_rfl, ← List.map_reverse, Function.update_self, hq]
        · rw [if_neg hep, if_neg]
          exact fun hlt => hep (Fin.ext (by simp [p]; omega))
    have hN' : (fun e : Fin g => if (e : ℕ) < g - (j + 1) then holeMatrix w e else N e) =
        fun e : Fin g => if (e : ℕ) < g - (j + 1) then holeMatrix w e else
          if e = p then R * P * R' else N e := funext fun e => by
      refine if_congr Iff.rfl rfl ?_
      split_ifs with hep
      · subst hep
        rw [show R * P * R' = R * R' * N p * (R * R') by simp only [P, mul_assoc], hRR, one_mul,
          mul_one]
      · rfl
    rw [hN']
    by_cases hp : P true true = 0
    · have hb : P true false ≠ 0 := fun hb => by
        rw [hdet, hp, hb] at hP
        simp at hP
      set L : ℂ → Matrix Bool Bool ℂ := fun ε =>
        Matrix.of fun i j => if i = false ∧ j = true then ε else (1 : Matrix Bool Bool ℂ) i j
      set G : ℂ → ℂ := fun ε => traceCombination k S c (fun e : Fin g =>
        if (e : ℕ) < g - (j + 1) then holeMatrix w e else
          if e = p then R * (P * L ε) * R' else N e)
      have hG : Continuous G := by
        refine (differentiable_traceCombination k S c (F := fun ε (e : Fin g) =>
          if (e : ℕ) < g - (j + 1) then holeMatrix w e else
            if e = p then R * (P * L ε) * R' else N e) fun e => ?_).continuous
        have hL : Differentiable ℂ L := differentiable_matrix fun a b => by
          cases a <;> cases b <;> simp [L]
        split_ifs
        · exact differentiable_const _
        · exact ((differentiable_const R).fun_mul ((differentiable_const P).fun_mul hL)).fun_mul
            (differentiable_const R')
        · exact differentiable_const _
      have hne : ∀ ε ≠ 0, G ε = 0 := fun ε hε => good _ (by
        rw [Matrix.det_mul, hP, one_mul, hdet]
        simp [L]) (by simp [Matrix.mul_apply, L, hp, hb, hε])
      have h0 : L 0 = 1 := by
        ext a b; cases a <;> cases b <;> simp [L]
      have := tendsto_nhds_unique ((hG.tendsto 0).mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε => (hne ε hε).symm) :
          Tendsto G (𝓝[≠] 0) (𝓝 0))
      simpa [G, h0] using this
    · exact good P hP hp

end Canon.LoopOperator
