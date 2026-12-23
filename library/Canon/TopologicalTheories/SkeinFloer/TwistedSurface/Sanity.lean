import Canon.TopologicalTheories.SkeinFloer.TwistedSurface
import Canon.SU2Rep.SymplecticVolume
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.StabilisedPrefix
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TwistedForm
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.Nondegenerate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.WordCoordinates
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.RelatorPairing

/-!
# Tests of the neighbourhood in the twisted character variety and of its symplectic form

The last pair of the slice has the commutator which makes the tuple a twisted representation and
at `1` it is the anticommuting pair.  The form is compared with the cup product along the relator
of the tuple with its last pair, which gives its values, isotropy and non-degeneracy.  At every
representation in `SU(2)` it is minus Goldman's pairing, and at the representations of the surface
the neighbourhood is a chart of the quotient to first order.
-/

namespace FarTopology.SkeinFloer.TwistedSurfaceTests

open Matrix

noncomputable section

/-- The `2 × 2` complex matrices. -/
abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

/-- The square of an inverse principal square root. -/
theorem cpow_neg_half_mul_self {z : ℂ} (hz : z ≠ 0) :
    z ^ (-(1 / 2) : ℂ) * z ^ (-(1 / 2) : ℂ) = z⁻¹ := by
  rw [← Complex.cpow_add _ _ hz, show (-(1 / 2) : ℂ) + -(1 / 2) = -1 by norm_num,
    Complex.cpow_neg_one]

/-- A complex number of positive real part is not zero. -/
theorem ne_zero_of_re_pos {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun e => by simp [e] at h

/-- The factor normalises `r + J` to determinant one. -/
theorem sliceFactor_sq {C : M₂} (hC : C ∈ sliceDomain) :
    sliceFactor C * sliceFactor C * (1 + sliceSlope C ^ 2) = 1 := by
  rw [sliceFactor, cpow_neg_half_mul_self (ne_zero_of_re_pos hC.2.1),
    inv_mul_cancel₀ (ne_zero_of_re_pos hC.2.1)]

/-- The second matrix of the slice has determinant one. -/
theorem det_sliceSnd {C : M₂} (hC : C ∈ sliceDomain) : (sliceSnd C).det = 1 := by
  rw [← sliceFactor_sq hC, sliceSnd, det_smul, Fintype.card_fin, det_fin_two]
  simp [pairSnd]
  ring

/-- The first matrix of the slice has determinant one. -/
theorem det_sliceFst {C : M₂} (hC : C ∈ sliceDomain) : (sliceFst C).det = 1 := by
  rw [sliceFst, det_smul, Fintype.card_fin, sq, cpow_neg_half_mul_self (ne_zero_of_re_pos hC.2.2),
    inv_mul_cancel₀ (ne_zero_of_re_pos hC.2.2)]

/-- A matrix of determinant one and `a` half its diagonal sum satisfies
`(W - a)² = a² - 1`. -/
theorem sub_smul_mul_self (W : M₂) (a : ℂ) (ht : W.trace = 2 * a) (hd : W.det = 1) :
    (W - a • 1) * (W - a • 1) = (a ^ 2 - 1) • 1 := by
  rw [trace_fin_two] at ht
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination W 0 0 * ht - hd
  · linear_combination W 0 1 * ht
  · linear_combination W 1 0 * ht
  · linear_combination W 1 1 * ht - hd

/-- The slope is chosen so that `D B` and `B` have the same diagonal sum. -/
theorem torusTarget_mul_sliceSnd {C : M₂} (hC : C ∈ sliceDomain) :
    (torusTarget C * sliceSnd C).trace = 2 * (sliceFactor C * sliceSlope C) := by
  have h : sliceSlope C * (2 - (torusTarget C).trace) = torusTarget C 1 0 - torusTarget C 0 1 :=
    div_mul_cancel₀ _ hC.1
  rw [trace_fin_two] at h
  rw [sliceSnd, Matrix.mul_smul, trace_smul, trace_fin_two]
  simp [pairSnd, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -sliceFactor C * h

/-- The intertwiner carries the second matrix `B` to `D B`, `D = -C⁻¹`. -/
theorem intertwiner_mul {C : M₂} (hC : C ∈ sliceDomain) (h1 : C.det = 1) :
    sliceIntertwiner C * sliceSnd C =
      torusTarget C * sliceSnd C * sliceIntertwiner C := by
  have hdD : (torusTarget C).det = 1 := by
    rw [torusTarget, det_neg, det_adjugate]
    simp [h1]
  have hY := sub_smul_mul_self (torusTarget C * sliceSnd C) _ (torusTarget_mul_sliceSnd hC)
    (by rw [det_mul, hdD, det_sliceSnd hC, one_mul])
  have hX : (sliceFactor C • pairSnd) * (sliceFactor C • pairSnd) =
      ((sliceFactor C * sliceSlope C) ^ 2 - 1) • (1 : M₂) := by
    have hf := sliceFactor_sq hC
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pairSnd, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals linear_combination -hf
  have hB : sliceSnd C = (sliceFactor C * sliceSlope C) • 1 + sliceFactor C • pairSnd := by
    rw [sliceSnd, smul_add, smul_smul]
  unfold sliceIntertwiner
  conv_lhs => arg 2; rw [hB]
  generalize torusTarget C * sliceSnd C = W at hY ⊢
  generalize sliceFactor C * sliceSlope C = a at hY hX ⊢
  generalize sliceFactor C • pairSnd = X at hX ⊢
  generalize -(pairFst * pairSnd) = M
  obtain ⟨Y, rfl⟩ : ∃ Y, W = Y + a • 1 := ⟨W - a • 1, by simp⟩
  rw [add_sub_cancel_right] at hY ⊢
  have key : (Y * M + M * X) * X = Y * (Y * M + M * X) := by
    rw [add_mul, mul_assoc M, hX, mul_add, ← mul_assoc Y Y, hY, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one]
    noncomm_ring
  rw [mul_add, key, Matrix.mul_smul, mul_one, add_mul, Matrix.smul_mul, one_mul, add_comm]

/-- The slice gives a pair of commutator `-C⁻¹`: it completes a tuple to a twisted
representation. -/
theorem slice_commutator {C : M₂} (hC : C ∈ sliceDomain) (h1 : C.det = 1) :
    (commutatorLetters (sliceFst C) (sliceSnd C)).prod = -C.adjugate := by
  have hAB : sliceFst C * sliceSnd C = torusTarget C * sliceSnd C * sliceFst C := by
    rw [sliceFst, Matrix.smul_mul, intertwiner_mul hC h1, Matrix.mul_smul]
  simp only [commutatorLetters, List.prod_cons, List.prod_nil, mul_one]
  rw [← mul_assoc, ← mul_assoc, hAB, mul_assoc _ (sliceFst C), mul_adjugate, det_sliceFst hC,
    one_smul, mul_one, mul_assoc, mul_adjugate, det_sliceSnd hC, one_smul, mul_one, torusTarget]

/-- At the identity the target is `-1`. -/
theorem torusTarget_one : torusTarget 1 = -1 := by simp [torusTarget]

/-- At the identity the slope is `0`. -/
theorem sliceSlope_one : sliceSlope 1 = 0 := by simp [sliceSlope, torusTarget_one]

/-- At the identity the factor is `1`. -/
theorem sliceFactor_one : sliceFactor 1 = 1 := by simp [sliceFactor, sliceSlope_one]

/-- At the identity the intertwiner is twice `diag (i, -i)`. -/
theorem sliceIntertwiner_one : sliceIntertwiner 1 = (2 : ℂ) • pairFst := by
  rw [sliceIntertwiner, sliceSnd, torusTarget_one, sliceSlope_one, sliceFactor_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairFst, pairSnd] <;> ring

/-- The identity lies in the domain of the slice. -/
theorem one_mem_sliceDomain : (1 : M₂) ∈ sliceDomain := by
  refine ⟨?_, ?_, ?_⟩
  · simp [torusTarget_one]
  · simp [sliceSlope_one]
  · simp [sliceIntertwiner_one, pairFst, det_fin_two]

/-- Two products outside the domain: in the first `1 + r² = -3`, in the second the slope is zero
and the intertwiner has determinant `-1`. -/
theorem notMem_sliceDomain_examples :
    (!![Complex.I, 0; 4 * Complex.I, -Complex.I] : M₂) ∉ sliceDomain ∧
      (!![-1, 1; 1, -2] : M₂) ∉ sliceDomain := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := h.2.1
    norm_num [sliceSlope, torusTarget, adjugate_fin_two, trace_fin_two, div_pow, mul_pow] at h2
  · have h3 := h.2.2
    norm_num [sliceIntertwiner, sliceSnd, sliceFactor, sliceSlope, torusTarget, adjugate_fin_two,
      trace_fin_two, pairFst, pairSnd, det_fin_two] at h3

/-- At the identity the slice is the anticommuting pair. -/
theorem slice_one : sliceFst 1 = pairFst ∧ sliceSnd 1 = pairSnd := by
  refine ⟨?_, by simp [sliceSnd, sliceSlope_one, sliceFactor_one]⟩
  have hdet : (sliceIntertwiner 1).det = (4 : ℝ) := by
    simp [sliceIntertwiner_one, pairFst, det_fin_two]
    linear_combination -4 * Complex.I_mul_I
  rw [sliceFst, hdet, sliceIntertwiner_one, smul_smul]
  have h4 : ((4 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) = 1 / 2 := by
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4]
  simp

/-- The trivial tuple lies in the neighbourhood. -/
theorem trivial_mem (g : ℕ) :
    (fun _ => (1 : M₂) : SurfaceTuple g) ∈ twistedNeighbourhood g := by
  refine ⟨fun s => det_one, ?_⟩
  have h : commutatorProduct (fun _ => (1 : M₂) : SurfaceTuple g) = 1 := by
    refine List.prod_eq_one fun m hm => ?_
    have hI : ∀ s, matrixAt (fun _ => (1 : M₂) : SurfaceTuple g) s = 1 := fun s => rfl
    simp [surfaceLetters, commutatorLetters, hI] at hm
    tauto
  rw [h]
  exact one_mem_sliceDomain

/-- A tuple with a matrix of determinant other than one is outside. -/
theorem two_notMem :
    (fun _ => (2 : ℂ) • (1 : M₂) : SurfaceTuple 1) ∉ twistedNeighbourhood 1 :=
  fun h => by
    have := h.1 (Sum.inl 0)
    rw [show matrixAt (fun _ => (2 : ℂ) • (1 : M₂) : SurfaceTuple 1) (Sum.inl 0) =
      (2 : ℂ) • (1 : M₂) from rfl, det_smul] at this
    norm_num at this

/-- The anticommuting pair, whose commutator `-1` needs no further handle, is outside. -/
theorem pair_notMem :
    (Sum.elim (fun _ => pairFst) (fun _ => pairSnd) : SurfaceTuple 1) ∉
      twistedNeighbourhood 1 := by
  rintro ⟨-, h, -⟩
  refine h ?_
  have hp : commutatorProduct
      (Sum.elim (fun _ => pairFst) (fun _ => pairSnd) : SurfaceTuple 1) = -1 := by
    rw [commutatorProduct, surfaceLetters]
    change ([pairFst, pairSnd, pairFst.adjugate, pairSnd.adjugate] ++ ([] : List M₂)).prod = -1
    simp [pairFst, pairSnd, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hp, torusTarget]
  simp [adjugate_fin_two, trace_fin_two]
  norm_num

variable {ι : Type*}

/-- The matrix of a letter of a word: the matrix of its generator or its adjugate. -/
def letterMatrix (x : ι → M₂) : ι × Bool → M₂
  | (i, true) => x i
  | (i, false) => (x i).adjugate

/-- The product of the matrices of a word. -/
def wordMatrix (x : ι → M₂) (w : List (ι × Bool)) : M₂ := (w.map (letterMatrix x)).prod

/-- The derivative of `wordMatrix`, by the rule of Leibniz. -/
def wordVariation (x u : ι → M₂) : List (ι × Bool) → M₂
  | [] => 0
  | l :: w => letterMatrix u l * wordMatrix x w + letterMatrix x l * wordVariation x u w

/-- The value of the cocycle of a variation at a word. -/
def wordCocycle (x u : ι → M₂) (w : List (ι × Bool)) : M₂ :=
  wordVariation x u w * (wordMatrix x w).adjugate

/-- Twice the cup product of two variations along a word. -/
def formSum (x u v : ι → M₂) (w : List (ι × Bool)) : ℂ :=
  ∑ j ∈ Finset.range w.length,
    ((wordCocycle x u (w.take j) * wordCocycle x v (w.take (j + 1))).trace -
      (wordCocycle x v (w.take j) * wordCocycle x u (w.take (j + 1))).trace)

/-- The generators of the stabilised surface, the last index being the torus. -/
abbrev Gen (g : ℕ) := Fin (g + 1) ⊕ Fin (g + 1)

/-- The commutator word of a handle. -/
def block {g : ℕ} (i : Fin (g + 1)) : List (Gen g × Bool) :=
  [(Sum.inl i, true), (Sum.inr i, true), (Sum.inl i, false), (Sum.inr i, false)]

/-- The relator of the stabilised surface. -/
def relatorWord (g : ℕ) : List (Gen g × Bool) :=
  (List.finRange g).flatMap (fun i => block i.castSucc) ++ block (Fin.last g)

/-- The tuple with its last pair. -/
def stabilised {g : ℕ} (x : SurfaceTuple g) : Gen g → M₂ :=
  Sum.elim (Fin.snoc (fun i => matrixAt x (Sum.inl i)) (sliceFst (commutatorProduct x)))
    (Fin.snoc (fun i => matrixAt x (Sum.inr i)) (sliceSnd (commutatorProduct x)))

/-- The relator word has `4 (g + 1)` letters. -/
theorem length_relatorWord (g : ℕ) : (relatorWord g).length = 4 * (g + 1) := by
  simp [relatorWord, block, List.length_flatMap]
  ring

/-- The letters are those of the relator word at the tuple with its last pair. -/
theorem stabilisedLetters_eq {g : ℕ} (x : SurfaceTuple g) :
    stabilisedLetters x = (relatorWord g).map (letterMatrix (stabilised x)) := by
  rw [relatorWord, List.map_append, stabilisedLetters, List.map_flatMap]
  congr 1
  · rw [surfaceLetters, List.ofFn_eq_map, ← List.flatMap_def]
    refine congrArg (List.flatMap · _) (funext fun i => ?_)
    simp [block, letterMatrix, stabilised, commutatorLetters]
  · simp [block, letterMatrix, stabilised, commutatorLetters]

/-- A tuple of the neighbourhood and its last pair form a twisted representation. -/
theorem stabilised_twisted {g : ℕ} (x : SurfaceTuple g) (hx : x ∈ twistedNeighbourhood g) :
    (stabilisedLetters x).prod = -1 :=
  surfaceLetters_stabilise x ▸ (stabilise_mem_twistedRepresentations hx.1 hx.2).2

/-- The derivative of the matrix of a word along a curve of families. -/
theorem hasDerivAt_wordMatrix (X : ℂ → ι → M₂) (U : ι → M₂)
    (hX : ∀ i a b, HasDerivAt (fun t => X t i a b) (U i a b) 0) (w : List (ι × Bool))
    (i j : Fin 2) :
    HasDerivAt (fun t => wordMatrix (X t) w i j) (wordVariation (X 0) U w i j) 0 := by
  induction w generalizing i j with
  | nil => simpa [wordMatrix, wordVariation] using hasDerivAt_const (0 : ℂ) ((1 : M₂) i j)
  | cons l w ih =>
    have hl : ∀ a b : Fin 2, HasDerivAt (fun t => letterMatrix (X t) l a b)
        (letterMatrix U l a b) 0 := by
      intro a b
      rcases l with ⟨k, e⟩
      cases e
      · fin_cases a <;> fin_cases b <;>
          simp [letterMatrix, adjugate_fin_two]
        all_goals first | exact hX _ _ _ | exact (hX _ _ _).neg
      · exact hX k a b
    have := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hl i k).fun_mul (ih k j)
    simp only [wordMatrix, wordVariation, List.map_cons, List.prod_cons, Matrix.mul_apply,
      Matrix.add_apply, ← Finset.sum_add_distrib] at this ⊢
    exact this

/-- The product of the surface commutators is a polynomial map. -/
theorem differentiable_commutatorProduct {g : ℕ} (a b : Fin 2) :
    Differentiable ℂ fun x : SurfaceTuple g => commutatorProduct x a b := by
  have key : ∀ (l : List (SurfaceTuple g → M₂)),
      (∀ f ∈ l, ∀ a b, Differentiable ℂ fun x => f x a b) →
      ∀ a b, Differentiable ℂ fun x => (l.map fun f => f x).prod a b := by
    intro l hl
    induction l with
    | nil => intro a b; simp [differentiable_const]
    | cons f l ih =>
      intro a b
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      exact Differentiable.fun_sum fun k _ => (hl f (by simp) a k).fun_mul
        (ih (fun h hh => hl h (by simp [hh])) k b)
  have h := key ((List.finRange g).flatMap fun i =>
    [fun x => matrixAt x (Sum.inl i), fun x => matrixAt x (Sum.inr i),
      fun x => (matrixAt x (Sum.inl i)).adjugate, fun x => (matrixAt x (Sum.inr i)).adjugate])
      ?_ a b
  · convert h using 3 with x
    simp [commutatorProduct, surfaceLetters, commutatorLetters, List.ofFn_eq_map,
      List.flatMap_def, Function.comp_def]
  · intro f hf
    have hent : ∀ (s : Fin g ⊕ Fin g) (c d : Fin 2),
        Differentiable ℂ fun x : SurfaceTuple g => matrixAt x s c d := by
      intro s c d
      unfold matrixAt
      simp only [Matrix.of_apply]
      fun_prop
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    obtain ⟨i, rfl | rfl | rfl | rfl⟩ := hf <;> intro c d <;>
      first
        | exact hent _ _ _
        | (fin_cases c <;> fin_cases d <;> simp [adjugate_fin_two] <;> exact hent _ _ _)

/-- The slice is differentiable on its domain, entry by entry. -/
theorem differentiableAt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → M₂) (x : E) (hF : ∀ a b, DifferentiableAt ℂ (fun y => F y a b) x)
    (hx : F x ∈ sliceDomain) (a b : Fin 2) :
    DifferentiableAt ℂ (fun y => sliceFst (F y) a b) x ∧
      DifferentiableAt ℂ (fun y => sliceSnd (F y) a b) x := by
  have hT : ∀ c d, DifferentiableAt ℂ (fun y => torusTarget (F y) c d) x := by
    intro c d
    fin_cases c <;> fin_cases d <;> simp [torusTarget, adjugate_fin_two]
    all_goals exact hF _ _
  have hr : DifferentiableAt ℂ (fun y => sliceSlope (F y)) x := by
    simp only [sliceSlope, trace_fin_two]
    have hden : DifferentiableAt ℂ
        (fun y => 2 - (torusTarget (F y) 0 0 + torusTarget (F y) 1 1)) x :=
      ((hT 0 0).fun_add (hT 1 1)).const_sub 2
    have hnum := (hT 1 0).fun_sub (hT 0 1)
    simp only [div_eq_mul_inv]
    exact hnum.fun_mul (hden.fun_inv (by simpa [trace_fin_two] using hx.1))
  have hs : DifferentiableAt ℂ (fun y => sliceFactor (F y)) x := by
    simp only [sliceFactor]
    exact DifferentiableAt.cpow ((hr.fun_pow 2).const_add 1) (differentiableAt_const _)
      (Or.inl hx.2.1)
  have hB : ∀ c d, DifferentiableAt ℂ (fun y => sliceSnd (F y) c d) x := by
    intro c d
    simp only [sliceSnd, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact hs.fun_mul (DifferentiableAt.fun_add (hr.fun_mul (differentiableAt_const _))
      (differentiableAt_const (pairSnd c d)))
  have hI : ∀ c d, DifferentiableAt ℂ (fun y => sliceIntertwiner (F y) c d) x := by
    intro c d
    simp only [sliceIntertwiner, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    fun_prop
  refine ⟨?_, hB a b⟩
  simp only [sliceFst, Matrix.smul_apply, smul_eq_mul]
  have hdet : DifferentiableAt ℂ (fun y => (sliceIntertwiner (F y)).det) x := by
    simp only [det_fin_two]
    exact ((hI 0 0).fun_mul (hI 1 1)).fun_sub ((hI 0 1).fun_mul (hI 1 0))
  exact (hdet.cpow (differentiableAt_const _) (Or.inl hx.2.2)).fun_mul (hI a b)

/-- The derivative of the tuple with its last pair in a direction. -/
def stabilisedVariation {g : ℕ} (x v : SurfaceTuple g) : Gen g → M₂ := fun s =>
  Matrix.of fun a b => fderiv ℂ (fun y => stabilised y s a b) x v

/-- The entries of the tuple with its last pair are holomorphic on the neighbourhood. -/
theorem differentiableAt_stabilised {g : ℕ} (x : SurfaceTuple g)
    (hx : x ∈ twistedNeighbourhood g) (s : Gen g) (a b : Fin 2) :
    DifferentiableAt ℂ (fun y => stabilised y s a b) x := by
  have hsl := differentiableAt_slice (fun y : SurfaceTuple g => commutatorProduct y) x
    (fun c d => (differentiable_commutatorProduct c d).differentiableAt) hx.2 a b
  have hent : ∀ (t : Fin g ⊕ Fin g),
      DifferentiableAt ℂ (fun y : SurfaceTuple g => y t a b) x :=
    fun t => (differentiable_pi.1 (differentiable_pi.1
      (differentiable_pi.1 differentiable_id t) a) b).differentiableAt
  rcases s with i | i <;> induction i using Fin.lastCases with
  | last => simpa [stabilised] using by first | exact hsl.1 | exact hsl.2
  | cast k => simpa [stabilised, matrixAt] using hent _

/-- The derivative of a prefix of the relator is given by the rule of Leibniz. -/
theorem prefixDeriv_eq {g : ℕ} (x : SurfaceTuple g) (hx : x ∈ twistedNeighbourhood g)
    (v : SurfaceTuple g) (i : ℕ) :
    prefixDeriv i x v =
      wordCocycle (stabilised x) (stabilisedVariation x v) ((relatorWord g).take i) := by
  have hpre : prefixArray i = fun y : SurfaceTuple g =>
      (wordMatrix (stabilised y) ((relatorWord g).take i) : Fin 2 → Fin 2 → ℂ) := by
    funext y
    simp only [prefixArray, wordMatrix, stabilisedLetters_eq, List.map_take]
    rfl
  have hd : DifferentiableAt ℂ (prefixArray (g := g) i) x := by
    rw [hpre]
    refine differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => ?_
    induction (relatorWord g).take i generalizing a b with
    | nil => simp [wordMatrix]
    | cons l w ih =>
      simp only [wordMatrix, List.map_cons, List.prod_cons, Matrix.mul_apply]
      refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_mul ?_ (ih k b)
      rcases l with ⟨s, e⟩
      have := differentiableAt_stabilised x hx s
      cases e
      · fin_cases a <;> fin_cases k <;> simp [letterMatrix, adjugate_fin_two]
        all_goals exact this _ _
      · exact this _ _
  have hline : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : SurfaceTuple g → F),
      DifferentiableAt ℂ f x →
      HasDerivAt (fun t : ℂ => f (x + t • v)) (fderiv ℂ f x v) 0 := by
    intro F _ _ f hf
    have hl : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have h0 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by simpa using hf.hasFDerivAt
    exact h0.comp_hasDerivAt 0 hl
  have hval : ∀ a b, fderiv ℂ (prefixArray i) x v a b =
      wordVariation (stabilised x) (stabilisedVariation x v) ((relatorWord g).take i) a b := by
    intro a b
    have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hline _ hd) a) b
    have h2 := hasDerivAt_wordMatrix (fun t : ℂ => stabilised (x + t • v))
      (stabilisedVariation x v)
      (fun s c d => hline _ (differentiableAt_stabilised x hx s c d)) ((relatorWord g).take i) a b
    simp only [zero_smul, add_zero] at h2
    rw [hpre] at h1 ⊢
    exact h1.unique h2
  have hval' : (Matrix.ofLinearEquiv ℂ) (fderiv ℂ (prefixArray i) x v) =
      wordVariation (stabilised x) (stabilisedVariation x v) ((relatorWord g).take i) :=
    Matrix.ext hval
  simp only [prefixDeriv, wordCocycle, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe, LinearMap.mulRight_apply, hval']
  rw [hpre]
  rfl

/-- The form is half the cup product along the relator at the tuple with its last pair. -/
theorem twistedSurfaceForm_eq {g : ℕ} (x : SurfaceTuple g) (hx : x ∈ twistedNeighbourhood g)
    (v w : SurfaceTuple g) :
    twistedSurfaceForm stabilise x v w = (1 / 2) *
      formSum (stabilised x) (stabilisedVariation x v) (stabilisedVariation x w)
        (relatorWord g) := by
  rw [twistedSurfaceForm_apply_eq hx.2, formSum, length_relatorWord]
  simp only [prefixDeriv_eq x hx]

/-- The matrix of a concatenation is the product of the matrices. -/
theorem wordMatrix_append (x : ι → M₂) (w w' : List (ι × Bool)) :
    wordMatrix x (w ++ w') = wordMatrix x w * wordMatrix x w' := by
  simp [wordMatrix]

/-- The rule of Leibniz for the variation of a concatenation. -/
theorem wordVariation_append (x u : ι → M₂) (w w' : List (ι × Bool)) :
    wordVariation x u (w ++ w') =
      wordVariation x u w * wordMatrix x w' + wordMatrix x w * wordVariation x u w' := by
  induction w with
  | nil => simp [wordVariation, wordMatrix]
  | cons l w ih =>
    rw [List.cons_append, wordVariation, ih, wordMatrix_append, wordVariation]
    simp only [wordMatrix, List.map_cons, List.prod_cons]
    noncomm_ring

/-- A first segment with matrix one and both variations zero splits off. -/
theorem formSum_append (x u v : ι → M₂) (w w' : List (ι × Bool)) (h : wordMatrix x w = 1)
    (hu : wordVariation x u w = 0) (hv : wordVariation x v w = 0) :
    formSum x u v (w ++ w') = formSum x u v w + formSum x u v w' := by
  have key : ∀ (a : ι → M₂), wordVariation x a w = 0 → ∀ t : List (ι × Bool),
      wordCocycle x a (w ++ t) = wordCocycle x a t := by
    intro a ha t
    simp only [wordCocycle, wordVariation_append, wordMatrix_append, h, ha]
    simp
  unfold formSum
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.take_length_add_append,
      show w.length + j + 1 = w.length + (j + 1) by omega, List.take_length_add_append,
      key u hu, key v hv, key u hu, key v hv]

/-- Along commutators each of matrix one and variations zero twice the form is the sum over
them. -/
theorem formSum_blocks {g : ℕ} (x u v : Gen g → M₂) (l : List (Fin g))
    (h : ∀ i ∈ l, wordMatrix x (block i.castSucc) = 1 ∧
      wordVariation x u (block i.castSucc) = 0 ∧ wordVariation x v (block i.castSucc) = 0) :
    wordMatrix x (l.flatMap fun i => block i.castSucc) = 1 ∧
      wordVariation x u (l.flatMap fun i => block i.castSucc) = 0 ∧
      wordVariation x v (l.flatMap fun i => block i.castSucc) = 0 ∧
      formSum x u v (l.flatMap fun i => block i.castSucc) =
        (l.map fun i : Fin g => formSum x u v (block i.castSucc)).sum := by
  induction l with
  | nil => simp [wordMatrix, wordVariation, formSum]
  | cons i l ih =>
    obtain ⟨h1, h2, h3⟩ := h i (by simp)
    obtain ⟨i1, i2, i3, i4⟩ := ih fun j hj => h j (by simp [hj])
    rw [List.flatMap_cons, wordMatrix_append, wordVariation_append, wordVariation_append,
      formSum_append x u v _ _ h1 h2 h3, List.map_cons, List.sum_cons, i4]
    simp [h1, h2, h3, i1, i2, i3]

/-- On the generators of the surface the variation is the vector itself. -/
theorem stabilisedVariation_castSucc {g : ℕ} (x v : SurfaceTuple g) (i : Fin g) :
    stabilisedVariation x v (Sum.inl i.castSucc) = matrixAt v (Sum.inl i) ∧
      stabilisedVariation x v (Sum.inr i.castSucc) = matrixAt v (Sum.inr i) := by
  have h : ∀ (s : Fin g ⊕ Fin g) (a b : Fin 2),
      fderiv ℂ (fun y : SurfaceTuple g => y s a b) x v = v s a b := by
    intro s a b
    have hd : DifferentiableAt ℂ (fun y : SurfaceTuple g => y s a b) x := by fun_prop
    have hl : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have h0 : HasFDerivAt (fun y : SurfaceTuple g => y s a b)
        (fderiv ℂ (fun y : SurfaceTuple g => y s a b) x) (x + (0 : ℂ) • v) := by
      simpa using hd.hasFDerivAt
    have h1 := h0.comp_hasDerivAt 0 hl
    exact h1.unique
      ((((hasDerivAt_id' (0 : ℂ)).mul_const (v s a b)).const_add (x s a b)).congr_deriv
        (one_mul _))
  constructor <;> ext a b <;> simpa [stabilisedVariation, stabilised, matrixAt] using h _ a b

/-- The derivative of the product of the surface commutators, by the rule of Leibniz. -/
theorem fderiv_commutatorProduct {g : ℕ} (x : SurfaceTuple g) (v : SurfaceTuple g) (a b : Fin 2) :
    fderiv ℂ (fun y : SurfaceTuple g => commutatorProduct y a b) x v =
      wordVariation (stabilised x) (stabilisedVariation x v)
        ((List.finRange g).flatMap fun i => block i.castSucc) a b := by
  have hline : ∀ f : SurfaceTuple g → ℂ, DifferentiableAt ℂ f x →
      HasDerivAt (fun t : ℂ => f (x + t • v)) (fderiv ℂ f x v) 0 := by
    intro f hf
    have hl : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have h0 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by simpa using hf.hasFDerivAt
    exact h0.comp_hasDerivAt 0 hl
  have e : ∀ y : SurfaceTuple g, commutatorProduct y =
      wordMatrix (Sum.elim (fun i => matrixAt y (Sum.inl i)) (fun i => matrixAt y (Sum.inr i)))
        ((List.finRange g).flatMap fun i =>
          [(Sum.inl i, true), (Sum.inr i, true), (Sum.inl i, false), (Sum.inr i, false)]) := by
    intro y
    rw [commutatorProduct, surfaceLetters, wordMatrix, List.map_flatMap, List.ofFn_eq_map,
      ← List.flatMap_def]
    simp [commutatorLetters, letterMatrix]
  have key : ∀ (X U : Gen g → M₂) (X' U' : Fin g ⊕ Fin g → M₂),
      (∀ i, X (Sum.inl i.castSucc) = X' (Sum.inl i)) →
      (∀ i, X (Sum.inr i.castSucc) = X' (Sum.inr i)) →
      (∀ i, U (Sum.inl i.castSucc) = U' (Sum.inl i)) →
      (∀ i, U (Sum.inr i.castSucc) = U' (Sum.inr i)) → ∀ l : List (Fin g),
      wordMatrix X (l.flatMap fun i => block i.castSucc) = wordMatrix X' (l.flatMap fun i =>
          [(Sum.inl i, true), (Sum.inr i, true), (Sum.inl i, false), (Sum.inr i, false)]) ∧
      wordVariation X U (l.flatMap fun i => block i.castSucc) =
        wordVariation X' U' (l.flatMap fun i =>
          [(Sum.inl i, true), (Sum.inr i, true), (Sum.inl i, false), (Sum.inr i, false)]) := by
    intro X U X' U' h1 h2 h3 h4 l
    induction l with
    | nil => simp [wordMatrix, wordVariation]
    | cons i l ih =>
      simp only [List.flatMap_cons, wordMatrix_append, wordVariation_append, ih.1, ih.2]
      have hb : wordMatrix X (block i.castSucc) = wordMatrix X'
            [(Sum.inl i, true), (Sum.inr i, true), (Sum.inl i, false), (Sum.inr i, false)] ∧
          wordVariation X U (block i.castSucc) = wordVariation X' U'
            [(Sum.inl i, true), (Sum.inr i, true), (Sum.inl i, false), (Sum.inr i, false)] := by
        simp [block, wordMatrix, wordVariation, letterMatrix, h1, h2, h3, h4]
      simp [hb.1, hb.2]
  have h2 := hasDerivAt_wordMatrix
    (fun t : ℂ => Sum.elim (fun i => matrixAt (x + t • v) (Sum.inl i))
      (fun i => matrixAt (x + t • v) (Sum.inr i)))
    (Sum.elim (fun i => matrixAt v (Sum.inl i)) (fun i => matrixAt v (Sum.inr i))) (fun s c d => by
      rcases s with s | s
      · exact (((hasDerivAt_id' (0 : ℂ)).mul_const (v (Sum.inl s) c d)).const_add
          (x (Sum.inl s) c d)).congr_deriv (one_mul _)
      · exact (((hasDerivAt_id' (0 : ℂ)).mul_const (v (Sum.inr s) c d)).const_add
          (x (Sum.inr s) c d)).congr_deriv (one_mul _))
    ((List.finRange g).flatMap fun i =>
      [(Sum.inl i, true), (Sum.inr i, true), (Sum.inl i, false), (Sum.inr i, false)]) a b
  simp only [zero_smul, add_zero, ← e] at h2
  have h1 := hline _ (differentiable_commutatorProduct a b x)
  rw [h1.unique h2]
  exact congrFun (congrFun (key (stabilised x) (stabilisedVariation x v)
    (Sum.elim (fun i => matrixAt x (Sum.inl i)) (fun i => matrixAt x (Sum.inr i)))
    (Sum.elim (fun i => matrixAt v (Sum.inl i)) (fun i => matrixAt v (Sum.inr i)))
    (fun i => by simp [stabilised]) (fun i => by simp [stabilised])
    (fun i => by simp [stabilisedVariation_castSucc x v i])
    (fun i => by simp [stabilisedVariation_castSucc x v i]) (List.finRange g)).2.symm a) b

/-- A direction which fixes the product of the surface commutators to first order does not move
the last pair. -/
theorem stabilisedVariation_last {g : ℕ} (x : SurfaceTuple g) (hx : x ∈ twistedNeighbourhood g)
    (v : SurfaceTuple g)
    (hv : wordVariation (stabilised x) (stabilisedVariation x v)
      ((List.finRange g).flatMap fun i => block i.castSucc) = 0) :
    stabilisedVariation x v (Sum.inl (Fin.last g)) = 0 ∧
      stabilisedVariation x v (Sum.inr (Fin.last g)) = 0 := by
  let C : SurfaceTuple g → Fin 2 → Fin 2 → ℂ := fun y => commutatorProduct y
  have hC : DifferentiableAt ℂ C x :=
    differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b =>
      (differentiable_commutatorProduct a b).differentiableAt
  have hd : fderiv ℂ C x v = 0 := by
    funext a b
    have := fderiv_commutatorProduct x v a b
    rw [hv] at this
    have h2 := (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hC.hasFDerivAt a) b).fderiv
    change fderiv ℂ (fun y : SurfaceTuple g => commutatorProduct y a b) x = _ at h2
    rw [h2] at this
    simpa using this
  have hmem : Matrix.of (C x) ∈ sliceDomain := hx.2
  constructor <;> ext a b
  · have hs := (differentiableAt_slice (fun z : Fin 2 → Fin 2 → ℂ => Matrix.of z) (C x)
      (fun c d => by simp only [Matrix.of_apply]; fun_prop) hmem a b).1
    have hcomp := fderiv_comp x hs hC
    simp only [stabilisedVariation, Matrix.of_apply, stabilised, Sum.elim_inl, Fin.snoc_last]
    rw [show (fun y : SurfaceTuple g => sliceFst (commutatorProduct y) a b) =
      (fun z : Fin 2 → Fin 2 → ℂ => sliceFst (Matrix.of z) a b) ∘ C from rfl, hcomp]
    simp [hd]
  · have hs := (differentiableAt_slice (fun z : Fin 2 → Fin 2 → ℂ => Matrix.of z) (C x)
      (fun c d => by simp only [Matrix.of_apply]; fun_prop) hmem a b).2
    have hcomp := fderiv_comp x hs hC
    simp only [stabilisedVariation, Matrix.of_apply, stabilised, Sum.elim_inr, Fin.snoc_last]
    rw [show (fun y : SurfaceTuple g => sliceSnd (commutatorProduct y) a b) =
      (fun z : Fin 2 → Fin 2 → ℂ => sliceSnd (Matrix.of z) a b) ∘ C from rfl, hcomp]
    simp [hd]

/-- For a `2 × 2` matrix `m` and a variation `u` the derivative of `m adj m` is a scalar. -/
theorem mul_adjugate_add (m u : M₂) :
    u * m.adjugate + m * u.adjugate = (m.adjugate * u).trace • (1 : M₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, Matrix.vecMul,
      dotProduct] <;> ring

/-- The tuples with every `A_i` trivial and determinants one lie in the neighbourhood: they are
the representations of the standard handlebody. -/
theorem handlebody_mem {g : ℕ} (x : SurfaceTuple g) (ha : ∀ i, matrixAt x (Sum.inl i) = 1)
    (hb : ∀ i, (matrixAt x (Sum.inr i)).det = 1) : x ∈ twistedNeighbourhood g := by
  refine ⟨fun s => by rcases s with i | i <;> simp [ha, hb], ?_⟩
  have h : commutatorProduct x = 1 := by
    rw [commutatorProduct, surfaceLetters, List.prod_flatten]
    refine List.prod_eq_one fun m hm => ?_
    simp only [List.mem_map, List.mem_ofFn] at hm
    obtain ⟨-, ⟨i, rfl⟩, rfl⟩ := hm
    simp [commutatorLetters, ha, mul_adjugate, hb]
  rw [h]
  exact one_mem_sliceDomain

/-- The subspace of the standard handlebody is isotropic. -/
theorem twistedSurfaceForm_handlebody {g : ℕ} (x v w : SurfaceTuple g)
    (ha : ∀ i, matrixAt x (Sum.inl i) = 1) (hb : ∀ i, (matrixAt x (Sum.inr i)).det = 1)
    (hva : ∀ i, matrixAt v (Sum.inl i) = 0) (hwa : ∀ i, matrixAt w (Sum.inl i) = 0)
    (hvb : ∀ i, ((matrixAt x (Sum.inr i)).adjugate * matrixAt v (Sum.inr i)).trace = 0)
    (hwb : ∀ i, ((matrixAt x (Sum.inr i)).adjugate * matrixAt w (Sum.inr i)).trace = 0) :
    twistedSurfaceForm stabilise x v w = 0 := by
  have hx := handlebody_mem x ha hb
  rw [twistedSurfaceForm_eq x hx, relatorWord]
  have hS : ∀ i : Fin g, stabilised x (Sum.inl i.castSucc) = 1 ∧
      stabilised x (Sum.inr i.castSucc) = matrixAt x (Sum.inr i) := fun i => by
    simp [stabilised, ha]
  have hsv := stabilisedVariation_castSucc x v
  have hsw := stabilisedVariation_castSucc x w
  have hblocks : ∀ i ∈ List.finRange g, wordMatrix (stabilised x) (block i.castSucc) = 1 ∧
      wordVariation (stabilised x) (stabilisedVariation x v) (block i.castSucc) = 0 ∧
      wordVariation (stabilised x) (stabilisedVariation x w) (block i.castSucc) = 0 := by
    intro i _
    have e1 := mul_adjugate_add (matrixAt x (Sum.inr i)) (matrixAt v (Sum.inr i))
    have e2 := mul_adjugate_add (matrixAt x (Sum.inr i)) (matrixAt w (Sum.inr i))
    rw [hvb, zero_smul] at e1
    rw [hwb, zero_smul] at e2
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [block, wordMatrix, wordVariation, letterMatrix, hS i, hsv i, hsw i, hva, hwa,
        mul_adjugate, hb, e1, e2]
  obtain ⟨h1, h2, h3, h4⟩ := formSum_blocks _ _ _ _ hblocks
  rw [formSum_append _ _ _ _ _ h1 h2 h3, h4]
  obtain ⟨hA, hB⟩ := stabilisedVariation_last x hx v h2
  obtain ⟨hA', hB'⟩ := stabilisedVariation_last x hx w h3
  have hlast : formSum (stabilised x) (stabilisedVariation x v) (stabilisedVariation x w)
      (block (Fin.last g)) = 0 := by
    simp [formSum, block, Finset.sum_range_succ, wordCocycle, wordVariation, letterMatrix, hA, hB]
  rw [hlast, add_zero, List.sum_eq_zero, mul_zero]
  intro c hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  have e1 := mul_adjugate_add (matrixAt x (Sum.inr i)) (matrixAt v (Sum.inr i))
  have e2 := mul_adjugate_add (matrixAt x (Sum.inr i)) (matrixAt w (Sum.inr i))
  rw [hvb, zero_smul] at e1
  rw [hwb, zero_smul] at e2
  simp [formSum, block, Finset.sum_range_succ, wordCocycle, wordMatrix, wordVariation,
    letterMatrix, hS i, hsv i, hsw i, hva, hwa, mul_adjugate, hb, e1, e2,
    Matrix.trace_mul_comm (matrixAt v (Sum.inr i) * _) (matrixAt w (Sum.inr i) * _)]

/-- At the trivial representation the form pairs `a_i` with `b_i` by the trace form: it is the
standard pairing of the first cohomology of the surface with values in `sl₂(ℂ)`. -/
theorem twistedSurfaceForm_trivial {g : ℕ} (v w : SurfaceTuple g)
    (hv : ∀ s, (matrixAt v s).trace = 0) (hw : ∀ s, (matrixAt w s).trace = 0) :
    twistedSurfaceForm stabilise (fun _ => (1 : M₂)) v w = ∑ i : Fin g,
      ((matrixAt v (Sum.inl i) * matrixAt w (Sum.inr i)).trace -
        (matrixAt w (Sum.inl i) * matrixAt v (Sum.inr i)).trace) := by
  set x : SurfaceTuple g := fun _ => (1 : M₂) with hxdef
  have hx : x ∈ twistedNeighbourhood g := trivial_mem g
  rw [twistedSurfaceForm_eq x hx, relatorWord]
  have h1' : ∀ s, matrixAt x s = 1 := fun s => rfl
  have hS : ∀ i : Fin g, stabilised x (Sum.inl i.castSucc) = 1 ∧
      stabilised x (Sum.inr i.castSucc) = 1 := fun i => by simp [stabilised, h1']
  have hadj : ∀ m : M₂, m.trace = 0 → m.adjugate = -m := fun m hm => by
    rw [trace_fin_two] at hm
    ext p q
    fin_cases p <;> fin_cases q <;> simp [adjugate_fin_two] <;> linear_combination hm
  have hblocks : ∀ i ∈ List.finRange g, wordMatrix (stabilised x) (block i.castSucc) = 1 ∧
      wordVariation (stabilised x) (stabilisedVariation x v) (block i.castSucc) = 0 ∧
      wordVariation (stabilised x) (stabilisedVariation x w) (block i.castSucc) = 0 := by
    intro i _
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [block, wordMatrix, wordVariation, letterMatrix, hS i,
        stabilisedVariation_castSucc x v i, stabilisedVariation_castSucc x w i,
        hadj _ (hv _), hadj _ (hw _)]
  obtain ⟨h1, h2, h3, h4⟩ := formSum_blocks _ _ _ _ hblocks
  rw [formSum_append _ _ _ _ _ h1 h2 h3, h4]
  obtain ⟨hA, hB⟩ := stabilisedVariation_last x hx v h2
  have hlast : formSum (stabilised x) (stabilisedVariation x v) (stabilisedVariation x w)
      (block (Fin.last g)) = 0 := by
    simp [formSum, block, Finset.sum_range_succ, wordCocycle, wordVariation, letterMatrix, hA, hB]
  rw [hlast, add_zero, ← List.sum_ofFn, List.ofFn_eq_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  simp [formSum, block, Finset.sum_range_succ, wordCocycle, wordMatrix, wordVariation,
    letterMatrix, hS i, stabilisedVariation_castSucc x v i, stabilisedVariation_castSucc x w i,
    hadj _ (hv _), hadj _ (hw _), Matrix.mul_add, Matrix.add_mul]
  rw [Matrix.trace_mul_comm (matrixAt w (Sum.inl i)) (matrixAt v (Sum.inl i)),
    Matrix.trace_mul_comm (matrixAt w (Sum.inr i)) (matrixAt v (Sum.inr i))]
  ring

/-- The diagonal pair at the trivial representation of the torus has value `2`. -/
theorem twistedSurfaceForm_trivial_value :
    twistedSurfaceForm (stabilise (g := 1)) (fun _ => (1 : M₂))
      (Sum.elim (fun _ => !![1, 0; 0, -1]) 0) (Sum.elim 0 fun _ => !![1, 0; 0, -1]) = 2 := by
  have h := twistedSurfaceForm_trivial (g := 1)
    (Sum.elim (fun _ => !![1, 0; 0, -1]) 0) (Sum.elim 0 fun _ => !![1, 0; 0, -1]) ?_ ?_
  · rw [h, Fin.sum_univ_one]
    show ((!![1, 0; 0, -1] : M₂) * !![1, 0; 0, -1]).trace - ((0 : M₂) * (0 : M₂)).trace = 2
    simp [Matrix.trace_fin_two]
    norm_num
  · rintro (i | i)
    · show (!![1, 0; 0, -1] : M₂).trace = 0
      simp [Matrix.trace_fin_two]
    · show (0 : M₂).trace = 0
      simp
  · rintro (i | i)
    · show (0 : M₂).trace = 0
      simp
    · show (!![1, 0; 0, -1] : M₂).trace = 0
      simp [Matrix.trace_fin_two]

/-- At the trivial representation the form is non-degenerate on the tangent vectors. -/
theorem twistedSurfaceForm_trivial_nondegenerate {g : ℕ} (v : SurfaceTuple g)
    (hv : ∀ s, (matrixAt v s).trace = 0)
    (h : ∀ w : SurfaceTuple g, (∀ s, (matrixAt w s).trace = 0) →
      twistedSurfaceForm stabilise (fun _ => (1 : M₂)) v w = 0) : v = 0 := by
  have pair : ∀ (c : Fin g ⊕ Fin g) (m : M₂), m.trace = 0 →
      ∑ k : Fin g, ((matrixAt v (Sum.inl k) *
        Pi.single (M := fun _ => M₂) c m (Sum.inr k)).trace -
        (Pi.single (M := fun _ => M₂) c m (Sum.inl k) * matrixAt v (Sum.inr k)).trace) = 0 := by
    intro c m hm
    have hs : ∀ s,
        (matrixAt (fun t => Pi.single (M := fun _ => M₂) c m t : SurfaceTuple g) s).trace
        = 0 := fun s => by
      show (Pi.single (M := fun _ => M₂) c m s).trace = 0
      rcases eq_or_ne s c with rfl | hsc
      · simpa using hm
      · simp [hsc]
    have := h _ hs
    rw [twistedSurfaceForm_trivial _ _ hv hs] at this
    exact this
  have zero : ∀ n : M₂, n.trace = 0 → (∀ m : M₂, m.trace = 0 → (n * m).trace = 0) →
      n = 0 := by
    intro n hn hm
    have e1 := hm !![1, 0; 0, -1] (by simp [trace_fin_two])
    have e2 := hm !![0, 1; 0, 0] (by simp [trace_fin_two])
    have e3 := hm !![0, 0; 1, 0] (by simp [trace_fin_two])
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3 hn
    ext p q
    fin_cases p <;> fin_cases q
    · simp; linear_combination (e1 + hn) / 2
    · simpa using e3
    · simpa using e2
    · simp; linear_combination (hn - e1) / 2
  funext s
  refine zero (matrixAt v s) (hv s) fun m hm => ?_
  rcases s with i | i
  · have := pair (Sum.inr i) m hm
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)] at this
    simpa using this
  · have := pair (Sum.inl i) m hm
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)] at this
    rw [Matrix.trace_mul_comm]
    simpa using this

/-- The principal inverse square root of a number of positive real part has positive real
part. -/
theorem re_cpow_neg_half_pos {z : ℂ} (h : 0 < z.re) : 0 < (z ^ (-(1 / 2) : ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero (ne_zero_of_re_pos h), Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (Complex.log z * (-(1 / 2) : ℂ)).im = -(z.arg / 2) := by
    simp [Complex.mul_im, Complex.log_im]
    ring
  rw [him]
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  rw [abs_lt] at h1
  constructor <;> linarith [Real.pi_pos]

/-- The slice meets every class once: two tuples of the neighbourhood whose completed tuples are
conjugate are equal, so the neighbourhood is a chart of the quotient by conjugation. -/
theorem slice_injective {g : ℕ} (x y : SurfaceTuple g) (hx : x ∈ twistedNeighbourhood g)
    (hy : y ∈ twistedNeighbourhood g) (K : M₂) (hK : K.det = 1)
    (h : ∀ s, matrixAt y s = K * matrixAt x s * K.adjugate)
    (hfst : sliceFst (commutatorProduct y) = K * sliceFst (commutatorProduct x) * K.adjugate)
    (hsnd : sliceSnd (commutatorProduct y) = K * sliceSnd (commutatorProduct x) * K.adjugate) :
    x = y := by
  have hK1 : K * K.adjugate = 1 := by rw [mul_adjugate, hK, one_smul]
  have hK2 : K.adjugate * K = 1 := by rw [adjugate_mul, hK, one_smul]
  have hC : commutatorProduct y = K * commutatorProduct x * K.adjugate := by
    have key : ∀ l : List (Fin g), (l.flatMap fun i =>
        commutatorLetters (matrixAt y (Sum.inl i)) (matrixAt y (Sum.inr i))).prod =
        K * (l.flatMap fun i =>
          commutatorLetters (matrixAt x (Sum.inl i)) (matrixAt x (Sum.inr i))).prod *
            K.adjugate := by
      intro l
      induction l with
      | nil => simp [hK1]
      | cons i l ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.prod_append, List.prod_append, ih]
        simp only [commutatorLetters, List.prod_cons, List.prod_nil, mul_one, h,
          adjugate_mul_distrib, adjugate_adjugate']
        simp only [Fintype.card_fin, Nat.reduceSub, pow_zero, one_smul, ← mul_assoc]
        simp only [mul_assoc _ K.adjugate K, hK2, mul_one]
    simpa [commutatorProduct, surfaceLetters, List.ofFn_eq_map, List.flatMap_def] using
      key (List.finRange g)
  have hxC := hx.2
  generalize commutatorProduct x = C at hC hfst hsnd hxC
  have hx2 : C ∈ sliceDomain → commutatorProduct y ∈ sliceDomain → x = y := by
    intro hC1 hC2
    generalize commutatorProduct y = C' at hC hfst hsnd hC2
    have hr := congrArg Matrix.trace hsnd
    rw [Matrix.trace_mul_comm, ← mul_assoc, hK2, one_mul, trace_fin_two, trace_fin_two] at hr
    simp [sliceSnd, pairSnd] at hr
    have hsq : sliceFactor C' * sliceFactor C' = sliceFactor C * sliceFactor C := by
      have e1 := sliceFactor_sq hC1
      have e2 := sliceFactor_sq hC2
      linear_combination e2 - e1 - (sliceFactor C' * sliceSlope C' +
        sliceFactor C * sliceSlope C) * hr / 2
    have hs : sliceFactor C' = sliceFactor C := by
      rcases mul_self_eq_mul_self_iff.1 hsq with e | e
      · exact e
      · have p1 : 0 < (sliceFactor C').re := re_cpow_neg_half_pos hC2.2.1
        have p2 : 0 < (sliceFactor C).re := re_cpow_neg_half_pos hC1.2.1
        rw [e, Complex.neg_re] at p1
        linarith
    have hne : sliceFactor C ≠ 0 := fun e => by
      have := sliceFactor_sq hC1
      simp [e] at this
    have hJ : pairSnd = K * pairSnd * K.adjugate := by
      have e : sliceFactor C' • pairSnd =
          K * (sliceFactor C • pairSnd) * K.adjugate := by
        have hr' : sliceFactor C' * sliceSlope C' = sliceFactor C * sliceSlope C := by
          linear_combination hr / 2
        have := hsnd
        rw [sliceSnd, sliceSnd, smul_add, smul_add, smul_smul, smul_smul, hr', mul_add, add_mul,
          Matrix.mul_smul, mul_one, Matrix.smul_mul, hK1] at this
        exact add_left_cancel this
      rw [hs, Matrix.mul_smul, Matrix.smul_mul] at e
      exact smul_right_injective M₂ hne e
    have hJK : pairSnd * K = K * pairSnd := by
      conv_lhs => rw [hJ, mul_assoc, hK2, mul_one]
    have k00 : K 1 1 = K 0 0 ∧ K 1 0 = -K 0 1 := by
      have e1 := congrFun (congrFun hJK 0) 0
      have e2 := congrFun (congrFun hJK 0) 1
      simp [pairSnd, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2
      exact ⟨e2, e1⟩
    set M : M₂ := -(pairFst * pairSnd) with hM
    set L := torusTarget C * sliceSnd C - (sliceFactor C * sliceSlope C) • (1 : M₂) -
      sliceFactor C • pairSnd with hL
    have hMX : ∀ a : ℂ, M * (a • pairSnd) = -((a • pairSnd) * M) := fun a => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hM, pairFst, pairSnd, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hT : sliceIntertwiner C = L * M := by
      rw [sliceIntertwiner, ← hM, hMX, hL, sub_mul (_ - _), ← sub_eq_add_neg]
    have hT' : sliceIntertwiner C' = K * L * K.adjugate * M := by
      rw [sliceIntertwiner, ← hM, hMX, ← sub_eq_add_neg, ← sub_mul]
      congr 1
      have hD : torusTarget C' = K * torusTarget C * K.adjugate := by
        rw [torusTarget, torusTarget, hC, adjugate_mul_distrib, adjugate_mul_distrib,
          adjugate_adjugate']
        simp [mul_assoc]
      have hr' : sliceFactor C' * sliceSlope C' = sliceFactor C * sliceSlope C := by
        linear_combination hr / 2
      have hDB : torusTarget C' * sliceSnd C' = K * (torusTarget C * sliceSnd C) * K.adjugate := by
        rw [hD, hsnd]
        simp only [← mul_assoc]
        rw [mul_assoc _ K.adjugate K, hK2, mul_one]
      rw [hDB, hr', hs, hL]
      simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hK1, ← hJ]
    set a := (sliceIntertwiner C).det ^ (-(1 / 2) : ℂ) with ha
    set b := (sliceIntertwiner C').det ^ (-(1 / 2) : ℂ) with hb
    have hapos : 0 < a.re := re_cpow_neg_half_pos hC1.2.2
    have hbpos : 0 < b.re := re_cpow_neg_half_pos hC2.2.2
    have hA := hfst
    rw [sliceFst, sliceFst, ← hb, ← ha, hT', hT] at hA
    have hcancel : b • (K.adjugate * M) = a • (M * K.adjugate) := by
      have hdet : (sliceIntertwiner C).det ≠ 0 := ne_zero_of_re_pos hC1.2.2
      rw [hT, det_mul] at hdet
      have hLdet : IsUnit (K * L).det := by
        rw [det_mul, hK, one_mul]
        exact (left_ne_zero_of_mul hdet).isUnit
      refine ((Matrix.isUnit_iff_isUnit_det (K * L)).2 hLdet).mul_left_cancel ?_
      rw [Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc, ← mul_assoc, hA, Matrix.mul_smul,
        Matrix.smul_mul]
      simp only [mul_assoc]
    have hab : ∀ i j, b * (K.adjugate * M) i j = a * (M * K.adjugate) i j := fun i j =>
      congrFun (congrFun hcancel i) j
    have c1 := hab 0 1
    have c2 := hab 0 0
    simp [hM, pairFst, pairSnd, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, k00.1,
      k00.2] at c1 c2
    have hq : K 0 1 = 0 := by
      have : (b + a) * K 0 1 = 0 := by
        linear_combination -Complex.I * c2 + (b + a) * K 0 1 * Complex.I_mul_I
      rcases mul_eq_zero.1 this with e | e
      · have := congrArg Complex.re e
        simp at this
        linarith
      · exact e
    have hp : K = K 0 0 • (1 : M₂) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k00.1, k00.2, hq]
    have hp2 : K 0 0 * K 0 0 = 1 := by
      have := hK
      rw [det_fin_two, k00.1, hq] at this
      linear_combination this
    funext s
    have e := h s
    rw [hp] at e
    simp [adjugate_smul, smul_smul, hp2] at e
    exact e.symm
  exact hx2 hxC hy.2

/-- Twice the form of an infinitesimal conjugation and a variation along an initial segment. -/
theorem formSum_conj (x : ι → M₂) (hx : ∀ i, (x i).det = 1) (v : ι → M₂) (c : M₂)
    (hc : c.trace = 0) (w : List (ι × Bool)) :
    formSum x (fun i => c * x i - x i * c) v w =
      (c * wordCocycle x v w).trace +
        (c * ((wordMatrix x w).adjugate * wordVariation x v w)).trace -
      (w.map fun l => (c * (letterMatrix v l * (letterMatrix x l).adjugate)).trace +
        (c * ((letterMatrix x l).adjugate * letterMatrix v l)).trace).sum := by
  have hl : ∀ l : ι × Bool, (letterMatrix x l).det = 1 := by
    rintro ⟨i, b⟩
    cases b <;> simp [letterMatrix, det_adjugate, hx]
  have hdet : ∀ t : List (ι × Bool), (wordMatrix x t).det = 1 := by
    intro t
    induction t with
    | nil => simp [wordMatrix]
    | cons l t ih =>
      simp only [wordMatrix, List.map_cons, List.prod_cons, det_mul] at ih ⊢
      rw [ih, hl, one_mul]
  have hvar : ∀ t : List (ι × Bool), wordVariation x (fun i => c * x i - x i * c) t =
      c * wordMatrix x t - wordMatrix x t * c := by
    intro t
    induction t with
    | nil => simp [wordVariation, wordMatrix]
    | cons l t ih =>
      have e : letterMatrix (fun i => c * x i - x i * c) l =
          c * letterMatrix x l - letterMatrix x l * c := by
        rcases l with ⟨i, b⟩
        cases b
        · ext p q
          fin_cases p <;> fin_cases q <;>
            simp [letterMatrix, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
              dotProduct] <;>
            rw [show c 1 1 = -c 0 0 by rw [trace_fin_two] at hc; linear_combination hc] <;> ring
        · rfl
      rw [wordVariation, e, ih]
      simp only [wordMatrix, List.map_cons, List.prod_cons]
      noncomm_ring
  induction w using List.reverseRec with
  | nil => simp [formSum, wordCocycle, wordVariation, wordMatrix]
  | append_singleton w l ih =>
    have hsum : formSum x (fun i => c * x i - x i * c) v (w ++ [l]) =
        formSum x (fun i => c * x i - x i * c) v w +
          ((wordCocycle x (fun i => c * x i - x i * c) w * wordCocycle x v (w ++ [l])).trace -
            (wordCocycle x v w * wordCocycle x (fun i => c * x i - x i * c) (w ++ [l])).trace) := by
      unfold formSum
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      · rw [List.take_append_of_le_length le_rfl, List.take_length]
        have : List.take (w.length + 1) (w ++ [l]) = w ++ [l] :=
          List.take_of_length_le (by simp)
        rw [this]
    have hP := mul_adjugate (wordMatrix x w)
    rw [hdet, one_smul] at hP
    have hL := mul_adjugate (letterMatrix x l)
    rw [hl, one_smul] at hL
    have hP' := adjugate_mul (wordMatrix x w)
    rw [hdet, one_smul] at hP'
    have hL' := adjugate_mul (letterMatrix x l)
    rw [hl, one_smul] at hL'
    rw [hsum, ih, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp only [wordCocycle, hvar, wordVariation_append, wordMatrix_append]
    simp only [wordVariation, wordMatrix, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, mul_zero, add_zero]
    set P := (w.map (letterMatrix x)).prod
    set L := letterMatrix x l
    set η := wordVariation x v w
    set K := letterMatrix v l
    replace hP : P * P.adjugate = 1 := hP
    replace hP' : P.adjugate * P = 1 := hP'
    rw [adjugate_mul_distrib]
    have a1 : (c * P - P * c) * P.adjugate = c - P * c * P.adjugate := by
      rw [sub_mul, mul_assoc, hP, mul_one]
    have a2 : (c * (P * L) - P * L * c) * (L.adjugate * P.adjugate) =
        c - P * (L * c * L.adjugate) * P.adjugate := by
      rw [sub_mul, show c * (P * L) * (L.adjugate * P.adjugate) =
        c * (P * ((L * L.adjugate) * P.adjugate)) by noncomm_ring, hL, one_mul, hP, mul_one]
      noncomm_ring
    have a3 : (η * L + P * K) * (L.adjugate * P.adjugate) =
        η * P.adjugate + P * (K * L.adjugate) * P.adjugate := by
      rw [add_mul, show η * L * (L.adjugate * P.adjugate) =
        η * ((L * L.adjugate) * P.adjugate) by noncomm_ring, hL, one_mul]
      noncomm_ring
    have a4 : L.adjugate * P.adjugate * (η * L + P * K) =
        L.adjugate * (P.adjugate * η) * L + L.adjugate * K := by
      rw [mul_add, show L.adjugate * P.adjugate * (P * K) =
        L.adjugate * ((P.adjugate * P) * K) by noncomm_ring, hP', one_mul]
      noncomm_ring
    rw [a1, a2, a3, a4]
    simp only [mul_add, sub_mul, mul_sub, trace_add, trace_sub]
    have t1 : (P * c * P.adjugate * (η * P.adjugate)).trace =
        (c * (P.adjugate * η)).trace := by
      rw [show P * c * P.adjugate * (η * P.adjugate) = P * (c * P.adjugate * η) * P.adjugate by
        noncomm_ring, Matrix.trace_mul_comm, ← mul_assoc, hP', one_mul, mul_assoc]
    have t2 : (P * c * P.adjugate * (P * (K * L.adjugate) * P.adjugate)).trace =
        (c * (K * L.adjugate)).trace := by
      rw [show P * c * P.adjugate * (P * (K * L.adjugate) * P.adjugate) =
        P * (c * ((P.adjugate * P) * (K * L.adjugate))) * P.adjugate by noncomm_ring, hP', one_mul,
        Matrix.trace_mul_comm, ← mul_assoc, hP', one_mul]
    have t3 : (η * P.adjugate * c).trace = (c * (η * P.adjugate)).trace :=
      Matrix.trace_mul_comm _ _
    have t4 : (η * P.adjugate * (P * (L * c * L.adjugate) * P.adjugate)).trace =
        (c * (L.adjugate * (P.adjugate * η) * L)).trace := by
      rw [show η * P.adjugate * (P * (L * c * L.adjugate) * P.adjugate) =
        η * (((P.adjugate * P) * (L * c * L.adjugate)) * P.adjugate) by noncomm_ring, hP', one_mul]
      rw [show η * (L * c * L.adjugate * P.adjugate) =
          (η * L) * (c * (L.adjugate * P.adjugate)) by
        noncomm_ring, Matrix.trace_mul_comm]
      exact congrArg Matrix.trace (by noncomm_ring)
    rw [t1, t2, t3, t4]
    ring

/-- The moment map: at a representation of the surface an infinitesimal conjugation pairs with
a vector `w` to the pairing of its generator with the derivative of the product of the
commutators along `w`. -/
theorem twistedSurfaceForm_conj {g : ℕ} (x : SurfaceTuple g) (hd : ∀ s, (matrixAt x s).det = 1)
    (hC : commutatorProduct x = 1) (c : M₂) (hc : c.trace = 0) (w : SurfaceTuple g)
    (hw : ∀ s, ((matrixAt x s).adjugate * matrixAt w s).trace = 0) :
    twistedSurfaceForm stabilise x (fun s => c * matrixAt x s - matrixAt x s * c) w =
      (c * wordVariation (stabilised x) (stabilisedVariation x w)
        ((List.finRange g).flatMap fun i => block i.castSucc)).trace := by
  set v : SurfaceTuple g := fun s => c * matrixAt x s - matrixAt x s * c with hv
  set W := (List.finRange g).flatMap fun i : Fin g => block i.castSucc with hW
  have hx : x ∈ twistedNeighbourhood g :=
    ⟨hd, by rw [hC]; exact one_mem_sliceDomain⟩
  rw [twistedSurfaceForm_eq x hx, relatorWord, ← hW]
  set X := stabilised x with hX
  set U := stabilisedVariation x v with hU
  set Z := stabilisedVariation x w with hZ
  have hdetX : ∀ s, (X s).det = 1 := by
    rintro (i | i) <;> induction i using Fin.lastCases <;>
      simp [hX, stabilised, hd, det_sliceFst hx.2, det_sliceSnd hx.2]
  have hmat : wordMatrix X W = 1 := by
    rw [← hC, hX, hW, commutatorProduct, surfaceLetters, wordMatrix, List.map_flatMap,
      List.ofFn_eq_map, ← List.flatMap_def]
    simp [block, commutatorLetters, letterMatrix, stabilised]
  have hUi := stabilisedVariation_castSucc x v
  have hZi := stabilisedVariation_castSucc x w
  have hlet : ∀ l ∈ W, letterMatrix U l = letterMatrix (fun s => c * X s - X s * c) l := by
    intro l hl
    simp only [hW, List.mem_flatMap, List.mem_finRange, true_and, block, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    have hv1 : ∀ s, matrixAt v s = c * matrixAt x s - matrixAt x s * c := fun s => rfl
    obtain ⟨i, rfl | rfl | rfl | rfl⟩ := hl <;>
      simp [letterMatrix, hU, hX, hUi i, stabilised, hv1]
  have hcong : ∀ t : List (Gen g × Bool), (∀ l ∈ t, l ∈ W) →
      wordVariation X U t = wordVariation X (fun s => c * X s - X s * c) t := by
    intro t ht
    induction t with
    | nil => rfl
    | cons l t ih =>
      rw [wordVariation, wordVariation, ih fun l' hl' => ht l' (by simp [hl']),
        hlet l (ht l (by simp))]
  have hlin : ∀ t : List (Gen g × Bool),
      wordVariation X (fun s => c * X s - X s * c) t = c * wordMatrix X t - wordMatrix X t * c := by
    intro t
    induction t with
    | nil => simp [wordVariation, wordMatrix]
    | cons l t ih =>
      have e : letterMatrix (fun s => c * X s - X s * c) l =
          c * letterMatrix X l - letterMatrix X l * c := by
        rcases l with ⟨i, e⟩
        cases e
        · ext p q
          fin_cases p <;> fin_cases q <;>
            simp [letterMatrix, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
              dotProduct] <;>
            rw [show c 1 1 = -c 0 0 by rw [trace_fin_two] at hc; linear_combination hc] <;> ring
        · rfl
      rw [wordVariation, e, ih]
      simp only [wordMatrix, List.map_cons, List.prod_cons]
      noncomm_ring
  have hUW : wordVariation X U W = 0 := by
    rw [hcong W fun _ h => h, hlin, hmat, mul_one, one_mul, sub_self]
  obtain ⟨hA, hB⟩ := stabilisedVariation_last x hx v hUW
  have hUzero : ∀ t : List (Gen g × Bool), (∀ l ∈ t, l ∈ block (Fin.last g)) →
      wordVariation X U t = 0 := by
    intro t ht
    induction t with
    | nil => rfl
    | cons l t ih =>
      rw [wordVariation, ih fun l' hl' => ht l' (by simp [hl'])]
      have := ht l (by simp)
      simp [block] at this
      rcases this with rfl | rfl | rfl | rfl <;> simp [letterMatrix, hU, hA, hB]
  have hsplit : formSum X U Z (W ++ block (Fin.last g)) = formSum X U Z W := by
    unfold formSum
    rw [List.length_append, Finset.sum_range_add]
    have key : ∀ t, (∀ l ∈ t, l ∈ block (Fin.last g)) → wordCocycle X U (W ++ t) = 0 := by
      intro t ht
      simp [wordCocycle, wordVariation_append, hUW, hUzero t ht]
    have h0 : ∀ j, ((wordCocycle X U ((W ++ block (Fin.last g)).take (W.length + j)) *
          wordCocycle X Z ((W ++ block (Fin.last g)).take (W.length + j + 1))).trace -
        (wordCocycle X Z ((W ++ block (Fin.last g)).take (W.length + j)) *
          wordCocycle X U ((W ++ block (Fin.last g)).take (W.length + j + 1))).trace) = 0 := by
      intro j
      rw [show W.length + j + 1 = W.length + (j + 1) by omega, List.take_length_add_append,
        List.take_length_add_append, key _ fun l hl => List.mem_of_mem_take hl,
        key _ fun l hl => List.mem_of_mem_take hl]
      simp
    simp only [h0, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  have hcoc : formSum X U Z W = formSum X (fun s => c * X s - X s * c) Z W := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [wordCocycle, hcong _ fun l hl => List.mem_of_mem_take hl]
  rw [hsplit, hcoc, formSum_conj X hdetX Z c hc W, wordCocycle, hmat, adjugate_one, mul_one,
    one_mul]
  have hzero : (W.map fun l => (c * (letterMatrix Z l * (letterMatrix X l).adjugate)).trace +
      (c * ((letterMatrix X l).adjugate * letterMatrix Z l)).trace).sum = 0 := by
    rw [hW]
    induction List.finRange g with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, add_zero]
      have key : ∀ (m u : M₂), m.det = 1 → (m.adjugate * u).trace = 0 →
          u.adjugate * m = -(m.adjugate * u) ∧ m * u.adjugate = -(u * m.adjugate) := by
        intro m u hm hu
        have e := mul_adjugate_add m u
        rw [hu, zero_smul] at e
        refine ⟨?_, eq_neg_of_add_eq_zero_right e⟩
        have h1 := adjugate_mul m
        rw [hm, one_smul] at h1
        have e' := congrArg (fun n => m.adjugate * n * m) e
        simp only [mul_add, add_mul, mul_zero, zero_mul] at e'
        rw [show m.adjugate * (u * m.adjugate) * m = m.adjugate * (u * (m.adjugate * m)) by
          noncomm_ring, h1, mul_one, show m.adjugate * (m * u.adjugate) * m =
          (m.adjugate * m) * (u.adjugate * m) by noncomm_ring, h1, one_mul] at e'
        exact eq_neg_of_add_eq_zero_right e'
      obtain ⟨a1, a2⟩ := key _ _ (hd (Sum.inl i)) (hw _)
      obtain ⟨b1, b2⟩ := key _ _ (hd (Sum.inr i)) (hw _)
      simp [block, letterMatrix, hX, hZ, hZi i, stabilised, adjugate_adjugate', a1, a2, b1, b2]
      ring
  rw [hzero, sub_zero]
  ring

/-- The cocycle of a variation `(a, b)` of a pair `(A, B)` has the values `a A⁻¹` at `A` and
`a A⁻¹ + A (b B⁻¹) A⁻¹` at `A B`: right translations, moved to the start of the word. -/
theorem relatorCocycle_first_second (x v : SurfaceTuple 1) (hd : ∀ s, (matrixAt x s).det = 1) :
    relatorCocycle 1 x v = matrixAt v (Sum.inl 0) * (matrixAt x (Sum.inl 0)).adjugate ∧
      relatorCocycle 2 x v = matrixAt v (Sum.inl 0) * (matrixAt x (Sum.inl 0)).adjugate +
        matrixAt x (Sum.inl 0) *
          (matrixAt v (Sum.inr 0) * (matrixAt x (Sum.inr 0)).adjugate) *
          (matrixAt x (Sum.inl 0)).adjugate := by
  have hl : ∀ y : SurfaceTuple 1, surfaceLetters y = commutatorLetters (matrixAt y (Sum.inl 0))
      (matrixAt y (Sum.inr 0)) := fun y => by simp [surfaceLetters, List.ofFn_succ]
  have e1 : relatorPrefix (g := 1) 1 = fun y => y (Sum.inl 0) := by
    funext y
    simp [relatorPrefix, hl, commutatorLetters, matrixAt]
    rfl
  have e2 : relatorPrefix (g := 1) 2 = fun y a b =>
      y (Sum.inl 0) a 0 * y (Sum.inr 0) 0 b + y (Sum.inl 0) a 1 * y (Sum.inr 0) 1 b := by
    funext y a b
    simp [relatorPrefix, hl, commutatorLetters, matrixAt, Matrix.mul_apply,
      Fin.sum_univ_two]
  let L : Fin 1 ⊕ Fin 1 → Fin 2 → Fin 2 → SurfaceTuple 1 →L[ℂ] ℂ := fun s a b =>
    (ContinuousLinearMap.proj (φ := fun _ : Fin 2 => ℂ) b).comp
      ((ContinuousLinearMap.proj (φ := fun _ : Fin 2 => Fin 2 → ℂ) a).comp
        (ContinuousLinearMap.proj (φ := fun _ : Fin 1 ⊕ Fin 1 => Fin 2 → Fin 2 → ℂ) s))
  have hp : ∀ (s : Fin 1 ⊕ Fin 1) (a b : Fin 2),
      HasFDerivAt (fun y : SurfaceTuple 1 => y s a b) (L s a b) x :=
    fun s a b => (L s a b).hasFDerivAt
  have d1 : fderiv ℂ (relatorPrefix (g := 1) 1) x v = v (Sum.inl 0) := by
    rw [e1]
    exact congrArg (· v) (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin 1 ⊕ Fin 1 => Fin 2 → Fin 2 → ℂ) (Sum.inl 0)).hasFDerivAt.fderiv
  have d2 : ∀ a b, fderiv ℂ (relatorPrefix (g := 1) 2) x v a b =
      (matrixAt v (Sum.inl 0) * matrixAt x (Sum.inr 0) +
        matrixAt x (Sum.inl 0) * matrixAt v (Sum.inr 0)) a b := by
    intro a b
    have h := fun c d => ((hp (Sum.inl 0) c 0).fun_mul (hp (Sum.inr 0) 0 d)).fun_add
      ((hp (Sum.inl 0) c 1).fun_mul (hp (Sum.inr 0) 1 d))
    rw [e2, (hasFDerivAt_pi.2 fun c => hasFDerivAt_pi.2 fun d => h c d).fderiv]
    simp [L, matrixAt, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have d2' : (Matrix.ofLinearEquiv ℂ) (fderiv ℂ (relatorPrefix (g := 1) 2) x v) =
      matrixAt v (Sum.inl 0) * matrixAt x (Sum.inr 0) +
        matrixAt x (Sum.inl 0) * matrixAt v (Sum.inr 0) := Matrix.ext d2
  have m2 : Matrix.of (relatorPrefix 2 x) = matrixAt x (Sum.inl 0) * matrixAt x (Sum.inr 0) := by
    ext a b
    simp [e2, matrixAt, Matrix.mul_apply, Fin.sum_univ_two]
  have m1 : Matrix.of (relatorPrefix 1 x) = matrixAt x (Sum.inl 0) := by rw [e1]; rfl
  have hP : ∀ i, relatorCocycle i x v = (Matrix.ofLinearEquiv ℂ) (fderiv ℂ (relatorPrefix i) x v) *
      (Matrix.of (relatorPrefix i x)).adjugate := fun i => by simp [relatorCocycle]
  have p1 : relatorCocycle 1 x v = matrixAt v (Sum.inl 0) * (matrixAt x (Sum.inl 0)).adjugate := by
    rw [hP, d1, m1]
    rfl
  have p2 : relatorCocycle 2 x v = matrixAt v (Sum.inl 0) * (matrixAt x (Sum.inl 0)).adjugate +
      matrixAt x (Sum.inl 0) * (matrixAt v (Sum.inr 0) * (matrixAt x (Sum.inr 0)).adjugate) *
        (matrixAt x (Sum.inl 0)).adjugate := by
    rw [hP, d2', m2, adjugate_mul_distrib, add_mul, mul_assoc,
      ← mul_assoc (matrixAt x (Sum.inr 0)), mul_adjugate, hd, one_smul, one_mul]
    simp only [mul_assoc]
  exact ⟨p1, p2⟩

/-- At the trivial representation the nilpotent vectors `e₁₂` at `A` and `e₂₁` at `B` have
value `1`. -/
theorem twistedSurfaceForm_trivial_nilpotent :
    twistedSurfaceForm (stabilise (g := 1)) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (Sum.elim (fun _ => !![0, 1; 0, 0]) 0) (Sum.elim 0 fun _ => !![0, 0; 1, 0]) = 1 := by
  have h := twistedSurfaceForm_trivial (g := 1)
    (Sum.elim (fun _ => !![0, 1; 0, 0]) 0) (Sum.elim 0 fun _ => !![0, 0; 1, 0]) ?_ ?_
  · rw [h, Fin.sum_univ_one]
    show ((!![0, 1; 0, 0] : M₂) * !![0, 0; 1, 0]).trace - ((0 : M₂) * (0 : M₂)).trace = 1
    simp [Matrix.trace_fin_two]
  · rintro (i | i)
    · show (!![0, 1; 0, 0] : M₂).trace = 0
      simp [Matrix.trace_fin_two]
    · show (0 : M₂).trace = 0
      simp
  · rintro (i | i)
    · show (0 : M₂).trace = 0
      simp
    · show (!![0, 0; 1, 0] : M₂).trace = 0
      simp [Matrix.trace_fin_two]

/-- The intertwiner in terms of the entries of the target. -/
theorem sliceIntertwiner_eq (C : M₂) : sliceIntertwiner C = (-Complex.I * sliceFactor C) •
    !![torusTarget C 0 0 + torusTarget C 0 1 * sliceSlope C - 1,
        torusTarget C 0 0 * sliceSlope C - torusTarget C 0 1 - sliceSlope C;
      torusTarget C 1 0 + torusTarget C 1 1 * sliceSlope C - sliceSlope C,
        torusTarget C 1 0 * sliceSlope C - torusTarget C 1 1 + 1] := by
  rw [sliceIntertwiner, sliceSnd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairFst, pairSnd, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- At the product `!![1, 0; 3, 1]` the last pair has rational coefficients. -/
theorem slice_three :
    (!![1, 0; 3, 1] : M₂) ∈ sliceDomain ∧ sliceSlope (!![1, 0; 3, 1] : M₂) = 3 / 4 ∧
      sliceFactor (!![1, 0; 3, 1] : M₂) = 4 / 5 ∧
      (sliceIntertwiner (!![1, 0; 3, 1] : M₂)).det ^ (-(1 / 2) : ℂ) = 1 / 2 := by
  have ht : torusTarget (!![1, 0; 3, 1] : M₂) = !![-1, 0; 3, -1] := by
    rw [torusTarget, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hr : sliceSlope (!![1, 0; 3, 1] : M₂) = 3 / 4 := by
    rw [sliceSlope, ht]
    simp [trace_fin_two]
    norm_num
  have hsq : ∀ a : ℝ, 0 < a → ((a * a : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) = (a⁻¹ : ℝ) :=
    fun a ha => by
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.rpow_two a |>.trans (sq a),
      ← Real.rpow_mul ha.le]
    norm_num [Real.rpow_neg_one]
  have hf : sliceFactor (!![1, 0; 3, 1] : M₂) = 4 / 5 := by
    rw [sliceFactor, hr,
      show (1 + (3 / 4) ^ 2 : ℂ) = (((5 / 4) * (5 / 4) : ℝ) : ℂ) by norm_num,
      hsq _ (by norm_num)]
    norm_num
  have hd : (sliceIntertwiner (!![1, 0; 3, 1] : M₂)).det = ((2 * 2 : ℝ) : ℂ) := by
    rw [sliceIntertwiner_eq, ht, hr, hf, det_smul, det_fin_two]
    simp
    ring_nf
    simp [Complex.I_sq]
  refine ⟨⟨?_, ?_, ?_⟩, hr, hf, ?_⟩
  · rw [ht]
    simp [trace_fin_two]
    norm_num
  · rw [hr, show (1 + (3 / 4) ^ 2 : ℂ) = (((25 / 16) : ℝ) : ℂ) by norm_num,
      Complex.ofReal_re]
    norm_num
  · rw [hd, Complex.ofReal_re]
    norm_num
  · rw [hd, hsq _ (by norm_num)]
    norm_num

/-- The derivative of the last pair along a curve of products through `!![1, 0; 3, 1]` along
which the determinant of the intertwiner is constant to first order. -/
theorem hasDerivAt_slice_three (Cc : ℂ → M₂) (h0 : Cc 0 = !![1, 0; 3, 1]) (p q u s r : ℂ)
    (hC : ∀ a b, HasDerivAt (fun t => Cc t a b) ((!![p, q; u, s] : M₂) a b) 0)
    (hr : 16 * r = 4 * (u - q) - 3 * (p + s)) (N : M₂)
    (hN : N = -Complex.I • ((-(48 / 125) * r) • !![-2, -(3 / 2); 3 / 2, 17 / 4] +
      (4 / 5 : ℂ) • !![-s + q * (3 / 4), -s * (3 / 4) - r - q - r;
        u + -p * (3 / 4) - r - r, u * (3 / 4) + 3 * r + p]))
    (hd : ((sliceIntertwiner (!![1, 0; 3, 1] : M₂)).adjugate * N).trace = 0) (a b : Fin 2) :
    HasDerivAt (fun t => sliceFst (Cc t) a b) ((1 / 2) * N a b) 0 ∧
      HasDerivAt (fun t => sliceSnd (Cc t) a b)
        (((-(48 / 125) * r) • ((3 / 4 : ℂ) • (1 : M₂) + pairSnd) +
          (4 / 5 * r) • (1 : M₂)) a b)
        0 := by
  obtain ⟨hmem, hr0, hf0, hk0⟩ := slice_three
  have t00 : HasDerivAt (fun t => torusTarget (Cc t) 0 0) (-s) 0 := by
    simpa [torusTarget, adjugate_fin_two] using (hC 1 1).fun_neg
  have t01 : HasDerivAt (fun t => torusTarget (Cc t) 0 1) q 0 := by
    simpa [torusTarget, adjugate_fin_two] using hC 0 1
  have t10 : HasDerivAt (fun t => torusTarget (Cc t) 1 0) u 0 := by
    simpa [torusTarget, adjugate_fin_two] using hC 1 0
  have t11 : HasDerivAt (fun t => torusTarget (Cc t) 1 1) (-p) 0 := by
    simpa [torusTarget, adjugate_fin_two] using (hC 0 0).fun_neg
  have hslope : HasDerivAt (fun t => sliceSlope (Cc t)) r 0 := by
    simp only [sliceSlope, trace_fin_two]
    refine ((t10.fun_sub t01).fun_div ((t00.fun_add t11).const_sub 2) ?_).congr_deriv ?_
    · simp [h0, torusTarget, adjugate_fin_two]
      norm_num
    · simp [h0, torusTarget, adjugate_fin_two]
      linear_combination -hr / 16
  have hfac : HasDerivAt (fun t => sliceFactor (Cc t)) (-(48 / 125) * r) 0 := by
    simp only [sliceFactor]
    refine (((hslope.fun_pow 2).const_add 1).cpow_const ?_).congr_deriv ?_
    · rw [h0]
      exact Or.inl hmem.2.1
    · rw [h0, Complex.cpow_sub _ _ (ne_zero_of_re_pos hmem.2.1), Complex.cpow_one, ← sliceFactor,
        hf0, hr0]
      ring
  have hI : ∀ c d, HasDerivAt (fun t => sliceIntertwiner (Cc t) c d) (N c d) 0 := by
    intro c d
    simp only [sliceIntertwiner_eq, Matrix.smul_apply, smul_eq_mul]
    fin_cases c <;> fin_cases d <;> simp
    · refine ((hfac.const_mul Complex.I).fun_mul
        ((t00.fun_add (t01.fun_mul hslope)).sub_const 1)).fun_neg.congr_deriv ?_
      rw [h0, hf0, hr0, hN]
      simp [torusTarget, adjugate_fin_two]
      ring
    · refine ((hfac.const_mul Complex.I).fun_mul
        (((t00.fun_mul hslope).fun_sub t01).fun_sub hslope)).fun_neg.congr_deriv ?_
      rw [h0, hf0, hr0, hN]
      simp [torusTarget, adjugate_fin_two]
      ring
    · refine ((hfac.const_mul Complex.I).fun_mul
        ((t10.fun_add (t11.fun_mul hslope)).fun_sub hslope)).fun_neg.congr_deriv ?_
      rw [h0, hf0, hr0, hN]
      simp [torusTarget, adjugate_fin_two]
      ring
    · refine ((hfac.const_mul Complex.I).fun_mul
        (((t10.fun_mul hslope).fun_sub t11).add_const 1)).fun_neg.congr_deriv ?_
      rw [h0, hf0, hr0, hN]
      simp [torusTarget, adjugate_fin_two]
      ring
  have hdet : HasDerivAt (fun t => (sliceIntertwiner (Cc t)).det) 0 0 := by
    simp only [det_fin_two]
    refine (((hI 0 0).fun_mul (hI 1 1)).fun_sub ((hI 0 1).fun_mul (hI 1 0))).congr_deriv ?_
    simp [trace_fin_two, adjugate_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at hd
    rw [h0]
    linear_combination hd
  refine ⟨?_, ?_⟩
  · simp only [sliceFst, Matrix.smul_apply, smul_eq_mul]
    refine ((hdet.cpow_const (by rw [h0]; exact Or.inl hmem.2.2)).fun_mul (hI a b)).congr_deriv ?_
    rw [h0, hk0]
    ring
  · simp only [sliceSnd, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    refine (hfac.fun_mul ((hslope.mul_const ((1 : M₂) a b)).add_const
      (pairSnd a b))).congr_deriv ?_
    rw [h0, hf0, hr0]
    ring

/-- The matrix, the two cocycle values and twice the cup product of an initial segment. -/
def HasPrefixData {ι : Type*} (x u v : ι → M₂) (t : List (ι × Bool)) (P Du Dv : M₂)
    (S : ℂ) : Prop :=
  wordMatrix x t = P ∧ wordCocycle x u t = Du ∧ wordCocycle x v t = Dv ∧ formSum x u v t = S

/-- The empty segment. -/
theorem hasPrefixData_nil {ι : Type*} (x u v : ι → M₂) :
    HasPrefixData x u v [] 1 0 0 0 := by
  simp [HasPrefixData, wordMatrix, wordCocycle, wordVariation, formSum]

/-- One more letter. -/
theorem HasPrefixData.append {ι : Type*} {x u v : ι → M₂} {t : List (ι × Bool)}
    {P Du Dv P' Du' Dv' L K J : M₂} {S S' : ℂ} (h : HasPrefixData x u v t P Du Dv S)
    {l : ι × Bool} (hL : letterMatrix x l = L) (hd : L.det = 1) (hK : letterMatrix u l = K)
    (hJ : letterMatrix v l = J)
    (e : P * L = P' ∧ Du + P * (K * L.adjugate) * P.adjugate = Du' ∧
      Dv + P * (J * L.adjugate) * P.adjugate = Dv')
    (eS : S + ((Du * Dv').trace - (Dv * Du').trace) = S') :
    HasPrefixData x u v (t ++ [l]) P' Du' Dv' S' := by
  obtain ⟨hP, hu, hv, hS⟩ := h
  obtain ⟨e1, e2, e3⟩ := e
  have key : ∀ z : ι → M₂, wordCocycle x z (t ++ [l]) = wordCocycle x z t +
      wordMatrix x t * (letterMatrix z l * (letterMatrix x l).adjugate) *
        (wordMatrix x t).adjugate := by
    intro z
    rw [wordCocycle, wordVariation_append, wordMatrix_append, adjugate_mul_distrib]
    simp only [wordVariation, wordMatrix, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, mul_zero, add_zero, wordCocycle]
    rw [add_mul, mul_assoc (wordVariation x z t), ← mul_assoc (letterMatrix x l), mul_adjugate,
      hL, hd, one_smul, one_mul]
    simp only [mul_assoc]
  have hu' : wordCocycle x u (t ++ [l]) = Du' := by rw [key, hu, hP, hK, hL, e2]
  have hv' : wordCocycle x v (t ++ [l]) = Dv' := by rw [key, hv, hP, hJ, hL, e3]
  refine ⟨by rw [← e1, ← hP, ← hL]; simp [wordMatrix], hu', hv', ?_⟩
  rw [← eS, ← hS]
  unfold formSum
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  · rw [List.take_append_of_le_length le_rfl, List.take_length,
      List.take_of_length_le (by simp : (t ++ [l]).length ≤ t.length + 1), hu, hv, hu', hv']

/-- The commutator of the surface for the values found below. -/
theorem hasPrefixData_surface_block (X U W : Gen 1 → M₂)
    (a1 : X (Sum.inl (Fin.castSucc 0)) = !![1, 0; 4, 1])
    (a2 : X (Sum.inr (Fin.castSucc 0)) = !![2, 0; 0, 1/2])
    (v3 : U (Sum.inl (Fin.castSucc 0)) = !![0, 0; 1, 0])
    (v4 : U (Sum.inr (Fin.castSucc 0)) = 0)
    (w3 : W (Sum.inl (Fin.castSucc 0)) = 0)
    (w4 : W (Sum.inr (Fin.castSucc 0)) = !![0, 1; 0, 0]) :
    HasPrefixData X U W (block (Fin.castSucc 0)) !![1, 0; 3, 1] !![0, 0; 3 / 4, 0]
      !![-2, 0; -14, 2] 1 := by
  have h0 := hasPrefixData_nil X U W
  have h1 : HasPrefixData X U W _ !![1, 0; 4, 1]
      !![0, 0; 1, 0]
      0
      0 :=
    h0.append (l := (Sum.inl (Fin.castSucc 0), true))
      a1 (by simp [det_fin_two]) v3 w3
      (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [adjugate_fin_two])
      (by simp)
  have h2 : HasPrefixData X U W _ !![2, 0; 8, (1 / 2)]
      !![0, 0; 1, 0]
      !![(-8), 2; (-32), 8]
      2 :=
    h1.append (l := (Sum.inr (Fin.castSucc 0), true))
      a2 (by simp [det_fin_two]) v4 w4
      (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [adjugate_fin_two] <;>
        ring_nf)
      (by simp [trace_fin_two])
  have h3 : HasPrefixData X U W _ !![2, 0; 6, (1 / 2)]
      !![0, 0; (3 / 4), 0]
      !![(-8), 2; (-32), 8]
      (5 / 2) :=
    h2.append (l := (Sum.inl (Fin.castSucc 0), false))
      (congrArg adjugate a1) (by simp [det_fin_two]) (congrArg adjugate v3) (congrArg adjugate w3)
      (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [adjugate_fin_two] <;>
        ring_nf)
      (by simp [trace_fin_two] <;> norm_num)
  have h4 : HasPrefixData X U W _ !![1, 0; 3, 1]
      !![0, 0; (3 / 4), 0]
      !![(-2), 0; (-14), 2]
      1 :=
    h3.append (l := (Sum.inr (Fin.castSucc 0), false))
      (congrArg adjugate a2) (by simp [det_fin_two]) (congrArg adjugate v4) (congrArg adjugate w4)
      (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [adjugate_fin_two] <;>
        ring_nf)
      (by simp [trace_fin_two] <;> norm_num)
  exact h4

/-- Twice the cup product along the relator of genus one for the values found below. -/
theorem formSum_off_representations (X U W : Gen 1 → M₂)
    (a1 : X (Sum.inl (Fin.castSucc 0)) = !![1, 0; 4, 1])
    (a2 : X (Sum.inr (Fin.castSucc 0)) = !![2, 0; 0, 1/2])
    (a3 : X (Sum.inl (Fin.last 1)) = !![(4 / 5) * Complex.I, (3 / 5) * Complex.I;
      (-3 / 5) * Complex.I, (-17 / 10) * Complex.I])
    (a4 : X (Sum.inr (Fin.last 1)) = !![3 / 5, 4 / 5; -4 / 5, 3 / 5])
    (v3 : U (Sum.inl (Fin.castSucc 0)) = !![0, 0; 1, 0])
    (v4 : U (Sum.inr (Fin.castSucc 0)) = 0)
    (v1 : U (Sum.inl (Fin.last 1)) = !![(-9 / 125) * Complex.I, (12 / 125) * Complex.I;
      (-12 / 125) * Complex.I, (-297 / 1000) * Complex.I])
    (v2 : U (Sum.inr (Fin.last 1)) = !![12 / 125, -9 / 125; 9 / 125, 12 / 125])
    (w3 : W (Sum.inl (Fin.castSucc 0)) = 0)
    (w4 : W (Sum.inr (Fin.castSucc 0)) = !![0, 1; 0, 0])
    (w1 : W (Sum.inl (Fin.last 1)) = !![(196 / 125) * Complex.I, (-53 / 125) * Complex.I;
      (53 / 125) * Complex.I, (496 / 125) * Complex.I])
    (w2 : W (Sum.inr (Fin.last 1)) = !![-128 / 125, 96 / 125; -96 / 125, -128 / 125]) :
    formSum X U W (relatorWord 1) = 16 / 25 := by
  have h4 := hasPrefixData_surface_block X U W a1 a2 v3 v4 w3 w4
  have h5 : HasPrefixData X U W _ !![(4 / 5) * Complex.I, (3 / 5) * Complex.I;
        (9 / 5) * Complex.I, (1 / 10) * Complex.I]
      !![(9 / 50), (-3 / 25); (153 / 200), (-9 / 50)]
      !![(-73 / 25), (32 / 25); (-483 / 50), (73 / 25)]
      1 :=
    h4.append (l := (Sum.inl (Fin.last 1), true))
      a3 (by simp [det_fin_two] <;> ring_nf <;> simp [Complex.I_sq]) v1 w1
      (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [adjugate_fin_two] <;>
        ring_nf <;> simp [Complex.I_sq] <;> norm_num)
      (by simp [trace_fin_two] <;> norm_num)
  have h6 : HasPrefixData X U W _ !![0, (1) * Complex.I; (1) * Complex.I, (3 / 2) * Complex.I]
      !![0, 0; (3 / 8), 0]
      !![(-1), 0; (-11 / 2), 1]
      (41 / 50) :=
    h5.append (l := (Sum.inr (Fin.last 1), true))
      a4 (by simp [det_fin_two] <;> norm_num) v2 w2
      (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [adjugate_fin_two] <;>
        ring_nf <;> simp [Complex.I_sq] <;> norm_num)
      (by simp [trace_fin_two] <;> norm_num)
  have h7 : HasPrefixData X U W _ !![(-3 / 5), (-4 / 5); (4 / 5), (-3 / 5)]
      !![0, (-3 / 25); (3 / 25), 0]
      !![0, (32 / 25); (-32 / 25), 0]
      (16 / 25) :=
    h6.append (l := (Sum.inl (Fin.last 1), false))
      (congrArg adjugate a3) (by simp [det_fin_two] <;> ring_nf <;> simp [Complex.I_sq])
      (congrArg adjugate v1) (congrArg adjugate w1)
      (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [adjugate_fin_two] <;>
        ring_nf <;> simp [Complex.I_sq] <;> norm_num)
      (by simp [trace_fin_two] <;> norm_num)
  have h8 : HasPrefixData X U W _ !![(-1), 0; 0, (-1)]
      0
      0
      (16 / 25) :=
    h7.append (l := (Sum.inr (Fin.last 1), false))
      (congrArg adjugate a4) (by simp [det_fin_two] <;> norm_num)
      (congrArg adjugate v2) (congrArg adjugate w2)
      (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [adjugate_fin_two] <;>
        ring_nf)
      (by simp)
  exact h8.2.2.2

/-- Off the representation variety the torus letters contribute: at `A = !![1, 0; 4, 1]`,
`B = !![2, 0; 0, 1/2]` the value on the variations of the lower entry of `A` and the upper entry
of `B` is `8/25`, while the letters of the surface alone give `1/2`. -/
theorem twistedSurfaceForm_value_off_representations :
    twistedSurfaceForm (stabilise (g := 1))
        (Sum.elim (fun _ => !![1, 0; 4, 1]) (fun _ => !![2, 0; 0, 1/2]))
      (Sum.elim (fun _ => !![0, 0; 1, 0]) 0) (Sum.elim 0 fun _ => !![0, 1; 0, 0]) = 8 / 25 := by
  obtain ⟨hmem, hr0, hf0, hk0⟩ := slice_three
  let x : SurfaceTuple 1 :=
    Sum.elim (fun _ a b => (!![1, 0; 4, 1] : M₂) a b) (fun _ a b => (!![2, 0; 0, 1/2] : M₂) a b)
  let v : SurfaceTuple 1 := Sum.elim (fun _ a b => (!![0, 0; 1, 0] : M₂) a b) 0
  let w : SurfaceTuple 1 := Sum.elim 0 (fun _ a b => (!![0, 1; 0, 0] : M₂) a b)
  change twistedSurfaceForm (stabilise (g := 1)) x v w = 8 / 25
  have hcp : ∀ y : SurfaceTuple 1, commutatorProduct y = matrixAt y (Sum.inl 0) *
      matrixAt y (Sum.inr 0) * (matrixAt y (Sum.inl 0)).adjugate *
      (matrixAt y (Sum.inr 0)).adjugate := fun y => by
    simp [commutatorProduct, surfaceLetters, List.ofFn_succ, commutatorLetters, mul_assoc]
  have hCv : ∀ t : ℂ, commutatorProduct (x + t • v) = !![1, 0; 3 + 3 / 4 * t, 1] :=
      fun t => by
    rw [hcp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x, v, matrixAt, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hCw : ∀ t : ℂ, commutatorProduct (x + t • w) =
      !![1 - 2 * t, 4 * t ^ 2; 3 - 8 * t, 1 + 2 * t + 16 * t ^ 2] := fun t => by
    rw [hcp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x, w, matrixAt, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hC0 : commutatorProduct x = !![1, 0; 3, 1] := by
    have := hCv 0
    rw [zero_smul, add_zero, mul_zero, add_zero] at this
    exact this
  have hx : x ∈ twistedNeighbourhood 1 := by
    refine ⟨?_, hC0 ▸ hmem⟩
    rintro (i | i)
    · show (!![1, 0; 4, 1] : M₂).det = 1
      simp [det_fin_two]
    · show (!![2, 0; 0, 1/2] : M₂).det = 1
      simp [det_fin_two]
  have hline : ∀ (z : SurfaceTuple 1) (s : Gen 1) (a b : Fin 2),
      HasDerivAt (fun t : ℂ => stabilised (x + t • z) s a b)
        (stabilisedVariation x z s a b) 0 := by
    intro z s a b
    have hl : HasDerivAt (fun t : ℂ => x + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add x
    have h0 : HasFDerivAt (fun y => stabilised y s a b)
        (fderiv ℂ (fun y => stabilised y s a b) x) (x + (0 : ℂ) • z) := by
      rw [zero_smul, add_zero]
      exact (differentiableAt_stabilised x hx s a b).hasFDerivAt
    exact h0.comp_hasDerivAt 0 hl
  have hI0 : sliceIntertwiner (!![1, 0; 3, 1] : M₂) =
      -Complex.I • !![-(8 / 5), -(6 / 5); 6 / 5, 17 / 5] := by
    rw [sliceIntertwiner_eq, hr0, hf0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torusTarget, adjugate_fin_two] <;> ring
  have hlast : ∀ (z : SurfaceTuple 1) (S T : M₂),
      (∀ a b, HasDerivAt (fun t : ℂ => sliceFst (commutatorProduct (x + t • z)) a b)
        (S a b) 0) →
      (∀ a b, HasDerivAt (fun t : ℂ => sliceSnd (commutatorProduct (x + t • z)) a b)
        (T a b) 0) →
      stabilisedVariation x z (Sum.inl (Fin.last 1)) = S ∧
        stabilisedVariation x z (Sum.inr (Fin.last 1)) = T := by
    intro z S T hS hT
    constructor <;> ext a b
    · refine (hline z (Sum.inl (Fin.last 1)) a b).unique ?_
      simp only [stabilised, Sum.elim_inl, Fin.snoc_last]
      exact hS a b
    · refine (hline z (Sum.inr (Fin.last 1)) a b).unique ?_
      simp only [stabilised, Sum.elim_inr, Fin.snoc_last]
      exact hT a b
  have dv := hasDerivAt_slice_three (fun t => commutatorProduct (x + t • v))
    (by simp [hC0]) 0 0 (3 / 4) 0 (3 / 16)
    (fun a b => by
      simp only [hCv]
      fin_cases a <;> fin_cases b <;> simp
      all_goals first
        | exact hasDerivAt_const _ _
        | simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (3 / 4 : ℂ))
    (by norm_num) (-Complex.I • !![18 / 125, -(24 / 125); 24 / 125, 297 / 500])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
    (by rw [hI0]; simp [adjugate_fin_two, trace_fin_two]
        ring)
  have dw := hasDerivAt_slice_three (fun t => commutatorProduct (x + t • w))
    (by simp [hC0]) (-2) 0 (-8) 2 (-2)
    (fun a b => by
      simp only [hCw]
      have h1 := hasDerivAt_id' (0 : ℂ)
      fin_cases a <;> fin_cases b <;> simp
      · simpa using (h1.const_mul (2 : ℂ)).const_sub (1 : ℂ)
      · simpa using (h1.fun_pow 2).const_mul (4 : ℂ)
      · simpa using (h1.const_mul (8 : ℂ)).const_sub (3 : ℂ)
      · simpa using ((h1.const_mul (2 : ℂ)).const_add (1 : ℂ)).fun_add
          ((h1.fun_pow 2).const_mul (16 : ℂ)))
    (by norm_num) (-Complex.I • !![-(392 / 125), 106 / 125; -(106 / 125), -(992 / 125)])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
    (by rw [hI0]; simp [adjugate_fin_two, trace_fin_two]
        ring)
  obtain ⟨v1, v2⟩ := hlast v !![(-9 / 125) * Complex.I, (12 / 125) * Complex.I;
      (-12 / 125) * Complex.I, (-297 / 1000) * Complex.I]
      !![12 / 125, -9 / 125; 9 / 125, 12 / 125]
    (fun a b => (dv a b).1.congr_deriv (by fin_cases a <;> fin_cases b <;> simp <;> ring))
    (fun a b => (dv a b).2.congr_deriv (by
      fin_cases a <;> fin_cases b <;> simp [pairSnd] <;> norm_num))
  obtain ⟨w1, w2⟩ := hlast w !![(196 / 125) * Complex.I, (-53 / 125) * Complex.I;
      (53 / 125) * Complex.I, (496 / 125) * Complex.I]
      !![-128 / 125, 96 / 125; -96 / 125, -128 / 125]
    (fun a b => (dw a b).1.congr_deriv (by fin_cases a <;> fin_cases b <;> simp <;> ring))
    (fun a b => (dw a b).2.congr_deriv (by
      fin_cases a <;> fin_cases b <;> simp [pairSnd] <;> norm_num))
  have hS : sliceFst (commutatorProduct x) =
      !![(4 / 5) * Complex.I, (3 / 5) * Complex.I; (-3 / 5) * Complex.I,
        (-17 / 10) * Complex.I] := by
    rw [hC0, sliceFst, hk0, hI0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hT : sliceSnd (commutatorProduct x) = !![3 / 5, 4 / 5; -4 / 5, 3 / 5] := by
    rw [hC0, sliceSnd, hr0, hf0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pairSnd] <;> norm_num
  have a1 : stabilised x (Sum.inl (Fin.castSucc 0)) = !![1, 0; 4, 1] := by
    simp only [stabilised, Sum.elim_inl, Fin.snoc_castSucc]; rfl
  have a2 : stabilised x (Sum.inr (Fin.castSucc 0)) = !![2, 0; 0, 1/2] := by
    simp only [stabilised, Sum.elim_inr, Fin.snoc_castSucc]; rfl
  have a3 : stabilised x (Sum.inl (Fin.last 1)) = sliceFst (commutatorProduct x) := by
    simp only [stabilised, Sum.elim_inl, Fin.snoc_last]
  have a4 : stabilised x (Sum.inr (Fin.last 1)) = sliceSnd (commutatorProduct x) := by
    simp only [stabilised, Sum.elim_inr, Fin.snoc_last]
  have v3 : stabilisedVariation x v (Sum.inl (Fin.castSucc 0)) = !![0, 0; 1, 0] :=
    (stabilisedVariation_castSucc x v 0).1.trans rfl
  have v4 : stabilisedVariation x v (Sum.inr (Fin.castSucc 0)) = 0 :=
    (stabilisedVariation_castSucc x v 0).2.trans rfl
  have w3 : stabilisedVariation x w (Sum.inl (Fin.castSucc 0)) = 0 :=
    (stabilisedVariation_castSucc x w 0).1.trans rfl
  have w4 : stabilisedVariation x w (Sum.inr (Fin.castSucc 0)) = !![0, 1; 0, 0] :=
    (stabilisedVariation_castSucc x w 0).2.trans rfl
  rw [twistedSurfaceForm_eq x hx, formSum_off_representations _ _ _ a1 a2 (a3.trans hS)
    (a4.trans hT) v3 v4 v1 v2 w3 w4 w1 w2]
  norm_num

section Goldman

open scoped MatrixGroups

variable {Γ : Type*} [Group Γ]

/-- A sum along a word splits at a concatenation. -/
theorem wordSum_append {α A : Type*} [AddCommGroup A] (x : α → Γ) (c : Γ → Γ → A) (P : Γ)
    (L L' : List (α × Bool)) :
    wordSum x c P (L ++ L') =
      wordSum x c P L + wordSum x c (P * FreeGroup.lift x (FreeGroup.mk L)) L' := by
  induction L generalizing P with
  | nil => simp [wordSum, ← FreeGroup.one_eq_mk]
  | cons p L ih =>
    obtain ⟨a, _ | _⟩ := p <;> simp [wordSum, ih, FreeGroup.lift_mk, mul_assoc] <;> abel

/-- Along a product of commutators a sum of a two-cochain is the sum over the Fox derivatives. -/
theorem wordSum_commutators {α A : Type*} [AddCommGroup A] (x : α → Γ) (c : Γ → Γ → A) {k : ℕ}
    (l : Fin k → α × α) (P : Γ) :
    wordSum x c P (List.ofFn fun i => [((l i).1, true), ((l i).2, true), ((l i).1, false),
        ((l i).2, false)]).flatten =
      ∑ i : Fin k,
        (c (P * SU2Rep.commutatorProd (fun j => x (l j).1) (fun j => x (l j).2) i) (x (l i).1)
        - c (P * SU2Rep.commutatorProd (fun j => x (l j).1) (fun j => x (l j).2) i * x (l i).1 *
            x (l i).2 * (x (l i).1)⁻¹) (x (l i).1)
        + c (P * SU2Rep.commutatorProd (fun j => x (l j).1) (fun j => x (l j).2) i * x (l i).1)
            (x (l i).2)
        - c (P * SU2Rep.commutatorProd (fun j => x (l j).1) (fun j => x (l j).2) i * (x (l i).1 *
            x (l i).2 * (x (l i).1)⁻¹ * (x (l i).2)⁻¹)) (x (l i).2)) := by
  induction k generalizing P with
  | zero => simp [wordSum]
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, wordSum_append, ih, Fin.sum_univ_succ]
    simp only [SU2Rep.commutatorProd, List.ofFn_succ, List.take_succ_cons, List.prod_cons,
      Fin.val_succ, Fin.val_zero, List.take_zero, List.prod_nil, mul_one, FreeGroup.lift_mk,
      List.map_cons, List.map_nil, cond_true, cond_false, wordSum, mul_assoc]
    abel

/-- A sum along a word is additive in the cochain. -/
theorem wordSum_add {α A : Type*} [AddCommGroup A] (x : α → Γ) (c d : Γ → Γ → A) (P : Γ)
    (L : List (α × Bool)) :
    wordSum x (fun p q => c p q + d p q) P L = wordSum x c P L + wordSum x d P L := by
  induction L generalizing P with
  | nil => simp [wordSum]
  | cons p L ih =>
    obtain ⟨a, _ | _⟩ := p <;> simp [wordSum, ih] <;> abel

/-- At every representation in `SU(2)` the form is minus the pairing of Goldman for the invariant
form `-Re tr (X Y)`. -/
theorem twistedSurfaceForm_eq_goldmanPairing {g : ℕ} {a b : Fin g → Γ}
    (hab : SU2Rep.IsStandardGenerators a b) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (u v : SU2Rep.cocycles ρ) :
    SU2Rep.goldmanPairing hab ρ u v = -(twistedSurfaceForm stabilise
      (fun s => (ρ (Sum.elim a b s)).1)
      (fun s => u.1 (Sum.elim a b s) * (ρ (Sum.elim a b s)).1)
      (fun s => v.1 (Sum.elim a b s) * (ρ (Sum.elim a b s)).1)).re := by
  let ρ' : Γ →* SL(2, ℂ) :=
    { toFun := fun p => ⟨(ρ p).1, (mem_specialUnitaryGroup_iff.1 (ρ p).2).2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p q => Subtype.ext (by rw [map_mul]; rfl) }
  have hinv : ∀ p, (ρ' p)⁻¹.1 = (ρ p)⁻¹.1 := fun p => by
    rw [← map_inv, ← map_inv]; rfl
  have hadj : ∀ p, (ρ p).1.adjugate = (ρ p)⁻¹.1 := fun p => by
    have := hinv p
    rw [Matrix.SpecialLinearGroup.coe_inv] at this
    exact this
  have hu : ∀ p q, u.1 (p * q) = u.1 p + (ρ' p).1 * u.1 q * (ρ' p)⁻¹.1 := fun p q => by
    rw [hinv]; exact u.2.2 p q
  have hv : ∀ p q, v.1 (p * q) = v.1 p + (ρ' p).1 * v.1 q * (ρ' p)⁻¹.1 := fun p q => by
    rw [hinv]; exact v.2.2 p q
  set x : SurfaceTuple g := fun s => (ρ (Sum.elim a b s)).1 with hxdef
  set X : Fin g ⊕ Fin g → Γ := Sum.elim a b with hX
  have hrel : FreeGroup.lift X (FreeGroup.mk (surfaceWord g)) = 1 := by
    have h := hab.2.ge (Subgroup.subset_normalClosure (Set.mem_singleton _))
    rw [MonoidHom.mem_ker] at h
    rw [mk_surfaceWord, Surface.surfaceRelator]
    simpa [SU2Rep.commutatorProd, commutatorElement_def, List.take_of_length_le] using h
  have hC : commutatorProduct x = 1 := by
    let c : Γ →* M₂ :=
      { toFun := fun p => (ρ p).1, map_one' := by simp, map_mul' := fun p q => by simp }
    have h := congrArg c hrel
    rw [map_one, FreeGroup.lift_mk, map_list_prod, List.map_map] at h
    rw [← h, commutatorProduct, surfaceLetters, surfaceWord, List.map_flatten, List.map_ofFn]
    refine congrArg (fun l : List (List M₂) => l.flatten.prod) (congrArg List.ofFn ?_)
    funext i
    simp [commutatorLetters, c, x, matrixAt]
    exact ⟨rfl, rfl, hadj _, hadj _⟩
  let T : SU2Rep.cocycles ρ → SurfaceTuple g := fun f s => f.1 (X s) * (ρ (X s)).1
  change _ = -(twistedSurfaceForm stabilise x (T u) (T v)).re
  have hx : x ∈ twistedNeighbourhood g :=
    ⟨fun s => (mem_specialUnitaryGroup_iff.1 (ρ (X s)).2).2, hC ▸ one_mem_sliceDomain⟩
  -- a prefix of the first part
  let lift₁ : (Fin g ⊕ Fin g) × Bool → Gen g × Bool :=
    Prod.map (Sum.map Fin.castSucc Fin.castSucc) id
  have hfirst : (List.finRange g).flatMap (fun i => block i.castSucc) =
      (surfaceWord g).map lift₁ := by
    rw [surfaceWord, List.map_flatten, List.map_ofFn, List.ofFn_eq_map, ← List.flatMap_def]
    rfl
  have hS : ∀ s, stabilised x (Sum.map Fin.castSucc Fin.castSucc s) = (ρ (X s)).1 := by
    rintro (i | i) <;> simp [stabilised] <;> rfl
  have hval : ∀ (f : SU2Rep.cocycles ρ) (l : List ((Fin g ⊕ Fin g) × Bool)),
      wordMatrix (stabilised x) (l.map lift₁) = (ρ (FreeGroup.lift X (FreeGroup.mk l))).1 ∧
      wordVariation (stabilised x) (stabilisedVariation x (T f))
          (l.map lift₁) =
        f.1 (FreeGroup.lift X (FreeGroup.mk l)) * (ρ (FreeGroup.lift X (FreeGroup.mk l))).1 := by
    intro f l
    have hV : ∀ s, stabilisedVariation x (T f)
        (Sum.map Fin.castSucc Fin.castSucc s) = f.1 (X s) * (ρ (X s)).1 := by
      rintro (i | i)
      · exact (stabilisedVariation_castSucc x _ i).1.trans rfl
      · exact (stabilisedVariation_castSucc x _ i).2.trans rfl
    have f1 : f.1 1 = 0 := by
      have h := f.2.2 1 1
      simp only [mul_one, one_mul, map_one, inv_one, OneMemClass.coe_one] at h
      exact left_eq_add.1 h
    induction l with
    | nil => simp [wordMatrix, wordVariation, ← FreeGroup.one_eq_mk, f1]
    | cons p l ih =>
      obtain ⟨s, e⟩ := p
      have hl : FreeGroup.lift X (FreeGroup.mk ((s, e) :: l)) =
          (bif e then X s else (X s)⁻¹) * FreeGroup.lift X (FreeGroup.mk l) := by
        simp [FreeGroup.lift_mk]
      have hm : letterMatrix (stabilised x) (lift₁ (s, e)) =
          (ρ (bif e then X s else (X s)⁻¹)).1 := by
        cases e <;> simp [lift₁, letterMatrix, hS, hadj, map_inv]
      have hvl : letterMatrix (stabilisedVariation x (T f))
          (lift₁ (s, e)) = f.1 (bif e then X s else (X s)⁻¹) *
            (ρ (bif e then X s else (X s)⁻¹)).1 := by
        cases e
        · simp only [lift₁, Prod.map, id, letterMatrix, hV, cond_false, adjugate_mul_distrib, hadj]
          have h := f.2.2 (X s)⁻¹ (X s)
          rw [inv_mul_cancel, f1] at h
          rw [eq_neg_of_add_eq_zero_left h.symm]
          have htr : (f.1 (X s)).adjugate = -f.1 (X s) := by
            have ht := (f.2.1 (X s)).2
            rw [trace_fin_two] at ht
            ext i j
            fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two] <;> linear_combination ht
          rw [htr, map_inv, inv_inv]
          have h1 : (ρ (X s)).1 * (ρ (X s))⁻¹.1 = 1 := by
            show (ρ (X s) * (ρ (X s))⁻¹).1 = 1
            rw [mul_inv_cancel]; rfl
          simp [mul_assoc, h1]
        · simp [lift₁, letterMatrix, hV]
      refine ⟨?_, ?_⟩
      · have := ih.1
        simp only [wordMatrix, List.map_cons, List.prod_cons] at this ⊢
        rw [hm, this, hl, map_mul]
        rfl
      · simp only [List.map_cons, wordVariation, hm, hvl, ih.1, ih.2, hl, map_mul]
        rw [f.2.2]
        generalize (bif e then X s else (X s)⁻¹) = q
        have h1 : (ρ q)⁻¹.1 * (ρ q).1 = 1 := by
          show ((ρ q)⁻¹ * ρ q).1 = 1
          rw [inv_mul_cancel]; rfl
        simp only [Submonoid.coe_mul, add_mul, mul_assoc]
        rw [← mul_assoc ((ρ q)⁻¹.1), h1, one_mul, add_comm]
  have f1 : ∀ f : SU2Rep.cocycles ρ, f.1 1 = 0 := fun f => by
    have h := f.2.2 1 1
    simp only [mul_one, one_mul, map_one, inv_one, OneMemClass.coe_one] at h
    exact left_eq_add.1 h
  have hlen : (surfaceWord g).length = 4 * g := by
    simp [surfaceWord, Function.comp_def, List.ofFn_eq_map, mul_comm]
  have hzero : ∀ (f : SU2Rep.cocycles ρ) (t : List (Gen g × Bool)),
      (∀ l ∈ t, l ∈ block (Fin.last g)) →
      wordVariation (stabilised x) (stabilisedVariation x (T f)) t =
        0 := by
    intro f t ht
    have hf := (hval f (surfaceWord g)).2
    rw [← hfirst, hrel, f1, zero_mul] at hf
    obtain ⟨hA, hB⟩ := stabilisedVariation_last x hx _ hf
    induction t with
    | nil => simp [wordVariation]
    | cons l t ih =>
      have hl : letterMatrix (stabilisedVariation x (T f)) l = 0 := by
        have := ht l (by simp)
        simp only [block, List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl <;> simp [letterMatrix, hA, hB]
      simp [wordVariation, hl, ih fun m hm => ht m (by simp [hm])]
  have hpre : ∀ (f : SU2Rep.cocycles ρ) (j : ℕ),
      prefixDeriv j x (T f) =
        f.1 (FreeGroup.lift X (FreeGroup.mk ((surfaceWord g).take j))) := by
    intro f j
    rw [prefixDeriv_eq x hx, relatorWord, hfirst, List.take_append, ← List.map_take,
      List.length_map, hlen, wordCocycle, wordVariation_append, wordMatrix_append,
      hzero f _ (fun l hl => List.mem_of_mem_take hl), mul_zero, add_zero,
      (hval f _).1, (hval f _).2]
    rcases le_or_gt j (4 * g) with h | h
    · rw [Nat.sub_eq_zero_of_le h, List.take_zero]
      simp only [wordMatrix, List.map_nil, List.prod_nil, mul_one, mul_assoc, mul_adjugate,
        (mem_specialUnitaryGroup_iff.1 (ρ _).2).2, one_smul]
    · rw [List.take_of_length_le (by omega), hrel, f1]
      simp
  rw [twistedSurfaceForm_eq_sum_edgeForm hx.2]
  simp only [hpre]
  have htail : ∀ j ∈ Finset.range (4 * (g + 1)), j ∉ Finset.range (4 * g) →
      edgeForm matrixTrace (u.1 (FreeGroup.lift X (FreeGroup.mk ((surfaceWord g).take j))))
        (v.1 (FreeGroup.lift X (FreeGroup.mk ((surfaceWord g).take j))))
        (u.1 (FreeGroup.lift X (FreeGroup.mk ((surfaceWord g).take (j + 1)))))
        (v.1 (FreeGroup.lift X (FreeGroup.mk ((surfaceWord g).take (j + 1))))) = 0 := by
    intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    rw [List.take_of_length_le (show (surfaceWord g).length ≤ j by omega), hrel, f1, f1]
    simp [edgeForm]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega)) htail, ← hlen]
  have hsum := sum_edgeForm_eq_wordSum_sub hu hv X (surfaceWord g) 1
  simp only [one_mul] at hsum
  rw [hsum]
  have hH : (fun p q => traceCup ρ' u.1 v.1 p q + traceCup ρ' v.1 u.1 p q) = fun p q =>
      (fun r => (u.1 r * v.1 r).trace) (p * q) - (fun r => (u.1 r * v.1 r).trace) p -
        (fun r => (u.1 r * v.1 r).trace) q := by
    funext p q
    have hPP : ∀ A B : M₂, ((ρ' p).1 * A * (ρ' p)⁻¹.1 * ((ρ' p).1 * B * (ρ' p)⁻¹.1)).trace =
        (A * B).trace := fun A B => by
      have h1 : (ρ' p)⁻¹.1 * (ρ' p).1 = 1 := congrArg Subtype.val (inv_mul_cancel (ρ' p))
      simp only [← mul_assoc]
      rw [trace_mul_comm]
      simp only [← mul_assoc, h1, one_mul]
      rw [mul_assoc A, h1, mul_one]
    simp only [traceCup, hu p q, hv p q, add_mul, mul_add, trace_add, hPP]
    rw [trace_mul_comm ((ρ' p).1 * u.1 q * (ρ' p)⁻¹.1) (v.1 p)]
    ring
  have hanti : wordSum X (traceCup ρ' v.1 u.1) 1 (surfaceWord g) =
      -wordSum X (traceCup ρ' u.1 v.1) 1 (surfaceWord g) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← wordSum_add, hH]
    refine (wordSum_coboundary X (fun r => (u.1 r * v.1 r).trace) 1 (surfaceWord g)).trans ?_
    rw [letterSum_eq_zero (mk_surfaceWord g ▸ surfaceRelator_mem_commutator g), hrel, mul_one]
    simp
  rw [hanti, sub_neg_eq_add, ← two_mul, ← mul_assoc, one_div,
    inv_mul_cancel₀ (two_ne_zero' ℂ), one_mul, surfaceWord,
    wordSum_commutators X _ (fun i : Fin g => (Sum.inl i, Sum.inr i)) 1, Complex.re_sum,
    ← Finset.sum_neg_distrib, SU2Rep.goldmanPairing, SU2Rep.goldmanForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hρ' : ∀ p, (ρ' p).1 = (ρ p).1 := fun _ => rfl
  simp only [SU2Rep.cupForm, traceCup, hinv, hρ', one_mul, hX, Sum.elim_inl, Sum.elim_inr,
    Complex.sub_re, Complex.add_re]
  ring

end Goldman

/-- The domain of the slice is open. -/
theorem isOpen_sliceDomain : IsOpen (sliceDomain : Set M₂) := by
  have hT : Continuous fun C : M₂ => torusTarget C := by
    unfold torusTarget
    fun_prop
  have hden : Continuous fun C : M₂ => 2 - (torusTarget C).trace := by fun_prop
  set U₁ : Set M₂ := {C | 2 - (torusTarget C).trace ≠ 0} with hU₁
  have o1 : IsOpen U₁ := isOpen_ne_fun hden continuous_const
  have hr : ContinuousOn sliceSlope U₁ :=
    (((hT.matrix_elem 1 0).sub (hT.matrix_elem 0 1)).continuousOn).div hden.continuousOn
      fun C h => h
  set U₂ : Set M₂ := U₁ ∩ (fun C => (1 + sliceSlope C ^ 2).re) ⁻¹' Set.Ioi 0 with hU₂
  have o2 : IsOpen U₂ := (Complex.continuous_re.comp_continuousOn
    (continuousOn_const.add (hr.pow 2))).isOpen_inter_preimage o1 isOpen_Ioi
  have hs : ContinuousOn sliceFactor U₂ :=
    ContinuousOn.cpow (continuousOn_const.add ((hr.mono Set.inter_subset_left).pow 2))
      continuousOn_const fun C h => Or.inl h.2
  have hI : ContinuousOn (fun C => (sliceIntertwiner C).det) U₂ := by
    have e : (fun C : M₂ => (sliceIntertwiner C).det) = fun C =>
        (-Complex.I * sliceFactor C) ^ 2 *
        ((torusTarget C 0 0 + torusTarget C 0 1 * sliceSlope C - 1) *
          (torusTarget C 1 0 * sliceSlope C - torusTarget C 1 1 + 1) -
        (torusTarget C 0 0 * sliceSlope C - torusTarget C 0 1 - sliceSlope C) *
          (torusTarget C 1 0 + torusTarget C 1 1 * sliceSlope C - sliceSlope C)) := by
      funext C
      rw [sliceIntertwiner_eq, det_smul, det_fin_two]
      simp
    rw [e]
    have h2 : ContinuousOn sliceSlope U₂ := hr.mono Set.inter_subset_left
    have t := fun p q => ((hT.matrix_elem p q).continuousOn : ContinuousOn _ U₂)
    exact ((continuousOn_const.mul hs).pow 2).mul
      (((((t 0 0).add ((t 0 1).mul h2)).sub continuousOn_const).mul
        ((((t 1 0).mul h2).sub (t 1 1)).add continuousOn_const)).sub
      (((((t 0 0).mul h2).sub (t 0 1)).sub h2).mul
        (((t 1 0).add ((t 1 1).mul h2)).sub h2)))
  have e : (sliceDomain : Set M₂) =
      U₂ ∩ (fun C => (sliceIntertwiner C).det.re) ⁻¹' Set.Ioi 0 := by
    ext C
    simp [sliceDomain, hU₂, hU₁, and_assoc]
  rw [e]
  exact (Complex.continuous_re.comp_continuousOn hI).isOpen_inter_preimage o2 isOpen_Ioi

/-- Every tuple of `SL₂(ℂ)` near a representation of the surface group belongs to the
neighbourhood. -/
theorem twistedNeighbourhood_mem_nhdsWithin {g : ℕ} (x : SurfaceTuple g)
    (hC : commutatorProduct x = 1) :
    twistedNeighbourhood g ∈ nhdsWithin x {y | ∀ s, (matrixAt y s).det = 1} := by
  have hc : Continuous fun y : SurfaceTuple g => commutatorProduct y :=
    continuous_matrix fun a b => (differentiable_commutatorProduct a b).continuous
  have h : (fun y : SurfaceTuple g => commutatorProduct y) ⁻¹' sliceDomain ∈ nhds x :=
    hc.continuousAt.preimage_mem_nhds (isOpen_sliceDomain.mem_nhds (hC ▸ one_mem_sliceDomain))
  exact Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds h) self_mem_nhdsWithin)
    fun y hy => ⟨hy.2, hy.1⟩

/-- In genus zero the chart is one point: the twisted character variety of the torus. -/
theorem twistedNeighbourhood_zero : twistedNeighbourhood 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ⟨fun s => isEmptyElim s, ?_⟩
  rw [show commutatorProduct x = 1 by simp [commutatorProduct, surfaceLetters]]
  exact one_mem_sliceDomain

/-- At every representation of the surface the form is non-degenerate on the tangent vectors. -/
theorem twistedSurfaceForm_nondegenerate {g : ℕ} (x : SurfaceTuple g)
    (hd : ∀ s, (matrixAt x s).det = 1) (hC : commutatorProduct x = 1) (v : SurfaceTuple g)
    (hv : ∀ s, (matrixAt v s * (matrixAt x s).adjugate).trace = 0)
    (h : ∀ w : SurfaceTuple g, (∀ s, (matrixAt w s * (matrixAt x s).adjugate).trace = 0) →
      twistedSurfaceForm stabilise x v w = 0) : v = 0 :=
  eq_zero_of_twistedSurfaceForm_eq_zero hd hC hv h

/-- The form is closed on every holomorphic family of tuples of the chart. -/
theorem twistedSurfaceForm_closed {g : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {σ : E → SurfaceTuple g} {U : Set E} (hU : IsOpen U)
    (hσ : AnalyticOnNhd ℂ σ U) (hσU : Set.MapsTo σ U (twistedNeighbourhood g)) {x : E} (hx : x ∈ U)
    (u v w : E) :
    let pull := fun (a b : E) (y : E) =>
      twistedSurfaceForm stabilise (σ y) (fderiv ℂ σ y a) (fderiv ℂ σ y b)
    fderiv ℂ (pull v w) x u + fderiv ℂ (pull w u) x v + fderiv ℂ (pull u v) x w = 0 := by
  intro pull
  have := FiniteDimensional.complete ℂ E
  let τ : (Fin 0 → ℂ) × E → SurfaceTuple g := fun y => σ y.2
  have hτ : AnalyticOnNhd ℂ τ (Prod.snd ⁻¹' U) := fun y hy =>
    (hσ y.2 hy).comp (x := y) analyticAt_snd
  have hd : ∀ y ∈ U, ∀ a : E, fderiv ℂ τ ((0 : Fin 0 → ℂ), y) ((0 : Fin 0 → ℂ), a) =
      fderiv ℂ σ y a := by
    intro y hy a
    have h1 : HasFDerivAt τ ((fderiv ℂ σ y).comp (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) E))
        ((0 : Fin 0 → ℂ), y) :=
      ((hσ y hy).differentiableAt.hasFDerivAt).comp _ hasFDerivAt_snd
    rw [h1.fderiv]
    rfl
  have hf := fderiv_fibreForm_cyclic (σ := τ) (hU.preimage continuous_snd) hτ
    (fun y hy => hσU hy) (x := ((0 : Fin 0 → ℂ), x)) hx u v w
  have key : ∀ a b c : E, fderiv ℂ (pull a b) x c =
      fderiv ℂ (fibreForm τ) ((0 : Fin 0 → ℂ), x) ((0 : Fin 0 → ℂ), c) a b := by
    intro a b c
    have h0 := (analyticAt_fibreForm (hU.preimage continuous_snd) hτ (fun y hy => hσU hy)
      (x := ((0 : Fin 0 → ℂ), x)) hx).differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt (fun y : E => fibreForm τ ((0 : Fin 0 → ℂ), y))
        ((fderiv ℂ (fibreForm τ) ((0 : Fin 0 → ℂ), x)).comp
          (ContinuousLinearMap.inr ℂ (Fin 0 → ℂ) E)) x :=
      h0.comp x (hasFDerivAt_prodMk_right _ x)
    have h2 := (h1.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
    have h3 : pull a b =ᶠ[nhds x] fun y : E => fibreForm τ ((0 : Fin 0 → ℂ), y) a b := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp only [fibreForm_apply, hd y hy, pull]
      rfl
    rw [h3.fderiv_eq, h2.fderiv]
    simp
  rw [key, key, key]
  exact hf

section Chart

open Filter Topology

/-- The variation of a word depends linearly on the variations of the letters. -/
theorem wordVariation_sub {ι : Type*} (x u u' : ι → M₂) (l : List (ι × Bool)) :
    wordVariation x (u - u') l = wordVariation x u l - wordVariation x u' l := by
  induction l with
  | nil => simp [wordVariation]
  | cons a l ih =>
    have h : letterMatrix (u - u') a = letterMatrix u a - letterMatrix u' a := by
      rcases a with ⟨k, _ | _⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [letterMatrix, adjugate_fin_two] <;> ring
      · rfl
    simp only [wordVariation, h, ih, sub_mul, mul_sub]
    abel

/-- At a representation of the surface group the velocities of the slice are tangent to the
twisted representations: determinants one and relator constant. -/
theorem stabilisedVariation_tangent {g : ℕ} (x v : SurfaceTuple g)
    (hdet : ∀ s, (matrixAt x s).det = 1) (hC : commutatorProduct x = 1)
    (hv : ∀ s, ((matrixAt x s).adjugate * matrixAt v s).trace = 0) :
    (∀ s, ((stabilised x s).adjugate * stabilisedVariation x v s).trace = 0) ∧
      wordVariation (stabilised x) (stabilisedVariation x v) (relatorWord g) = 0 := by
  have hx : x ∈ twistedNeighbourhood g :=
    ⟨hdet, hC ▸ one_mem_sliceDomain⟩
  let γ : ℂ → SurfaceTuple g := fun t => translate x (t • leftCoord x v)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    have hl : HasDerivAt (fun t : ℂ => t • leftCoord x v) (leftCoord x v) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (leftCoord x v)
    exact (((hasFDerivAt_translate x).comp_hasDerivAt_of_eq (0 : ℂ) hl (zero_smul ℂ _).symm
      ).congr_deriv (leftTangent_leftCoord (y := x) hdet hv) :)
  have hd : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, (matrixAt (γ t) s).det = 1 :=
    eventually_det_translate (y := fun _ => x) (continuous_id.smul continuous_const).continuousAt
      (zero_smul ℂ _) (Eventually.of_forall fun _ => hdet)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ twistedNeighbourhood g := by
    have hc : ContinuousAt (fun t => commutatorProduct (γ t)) 0 :=
      ((continuous_matrix fun a b => (differentiable_commutatorProduct a b).continuous)
        |>.continuousAt).comp hγ.continuousAt
    filter_upwards [hd, hc.eventually (isOpen_sliceDomain.mem_nhds (by simpa [hγ0] using hx.2))]
      with t h1 h2 using ⟨h1, h2⟩
  have hS : ∀ s a b, HasDerivAt (fun t => stabilised (γ t) s a b)
      (stabilisedVariation x v s a b) 0 := fun s a b => by
    have h : HasFDerivAt (fun y => stabilised y s a b)
        (fderiv ℂ (fun y => stabilised y s a b) x) (γ 0) := by
      rw [hγ0]
      exact (differentiableAt_stabilised x hx s a b).hasFDerivAt
    exact h.comp_hasDerivAt (0 : ℂ) hγ
  constructor
  · intro s
    have hdets : ∀ᶠ t in 𝓝 (0 : ℂ), (stabilised (γ t) s).det = 1 := by
      filter_upwards [hmem] with t ht
      rcases s with i | i <;> induction i using Fin.lastCases with
      | last => first
        | simpa [stabilised] using det_sliceFst ht.2
        | simpa [stabilised] using det_sliceSnd ht.2
      | cast i => simpa [stabilised] using ht.1 _
    have h2 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq
      (f₁ := fun t => (stabilised (γ t) s).det) hdets
    have h3 : HasDerivAt (fun t => (stabilised (γ t) s).det)
        (((stabilised x s).adjugate * stabilisedVariation x v s).trace) 0 := by
      simp only [det_fin_two]
      refine (((hS s 0 0).fun_mul (hS s 1 1)).fun_sub
        ((hS s 0 1).fun_mul (hS s 1 0))).congr_deriv ?_
      simp [hγ0, trace_fin_two, adjugate_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    exact h3.unique h2
  · ext a b
    have h1 := hasDerivAt_wordMatrix (fun t => stabilised (γ t)) (stabilisedVariation x v) hS
      (relatorWord g) a b
    simp only [hγ0] at h1
    have h2 := (hasDerivAt_const (0 : ℂ) ((-1 : M₂) a b)).congr_of_eventuallyEq
      (f₁ := fun t => wordMatrix (stabilised (γ t)) (relatorWord g) a b) <| by
        filter_upwards [hmem] with t ht
        rw [wordMatrix, ← stabilisedLetters_eq, stabilised_twisted _ ht]
    exact h1.unique h2

/-- A variation of the anticommuting pair which keeps the determinants and the commutator is a
conjugation. -/
theorem exists_conj_of_pair (a b : M₂) (ha : (pairFst.adjugate * a).trace = 0)
    (hb : (pairSnd.adjugate * b).trace = 0)
    (h : a * (pairSnd * (pairFst.adjugate * pairSnd.adjugate)) +
      pairFst * (b * (pairFst.adjugate * pairSnd.adjugate) +
        pairSnd * (a.adjugate * pairSnd.adjugate + pairFst.adjugate * b.adjugate)) = 0) :
    ∃ X : M₂, X.trace = 0 ∧ a = X * pairFst - pairFst * X ∧
      b = X * pairSnd - pairSnd * X := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  simp [pairFst, pairSnd, adjugate_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    at e00 e01 e10
  simp [pairFst, pairSnd, adjugate_fin_two, trace_fin_two, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] at ha hb
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  refine ⟨!![b 0 1 / 2, Complex.I * a 0 1 / 2; -(Complex.I * a 1 0) / 2, -(b 0 1 / 2)],
    by simp [trace_fin_two], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pairFst]
    · linear_combination (norm := (ring_nf; simp [Complex.I_sq]))
        (-Complex.I / 2) * e00 + (-Complex.I / 2) * hb
    · linear_combination (norm := (ring_nf; simp [Complex.I_sq])) (0 : ℂ) * e00
    · linear_combination (norm := (ring_nf; simp [Complex.I_sq])) (0 : ℂ) * e00
    · linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring))
        (-Complex.I / 2) * e00 + (-Complex.I / 2) * hb + -Complex.I * ha
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pairSnd]
    · linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring)) (-1 / 2 : ℂ) * e01
    · linear_combination -hb
    · linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring)) (1 / 2 : ℂ) * e10

/-- The neighbourhood is a chart of the quotient to first order: at a representation of the surface
group every tangent vector of the twisted representations of the stabilised surface is the velocity
of the slice at one tangent vector plus one infinitesimal conjugation. -/
theorem existsUnique_slice_add_conj {g : ℕ} (x : SurfaceTuple g)
    (hdet : ∀ s, (matrixAt x s).det = 1) (hC : commutatorProduct x = 1) (u : Gen g → M₂)
    (hu : ∀ s, ((stabilised x s).adjugate * u s).trace = 0)
    (hrel : wordVariation (stabilised x) u (relatorWord g) = 0) :
    ∃! p : SurfaceTuple g × M₂, (∀ s, ((matrixAt x s).adjugate * matrixAt p.1 s).trace = 0) ∧
      p.2.trace = 0 ∧
      ∀ s, u s = stabilisedVariation x p.1 s + (p.2 * stabilised x s - stabilised x s * p.2) := by
  have hM1 : wordMatrix (stabilised x) ((List.finRange g).flatMap fun i => block i.castSucc) =
      1 := by
    rw [← hC, wordMatrix, List.map_flatMap, commutatorProduct, surfaceLetters, List.ofFn_eq_map,
      ← List.flatMap_def]
    refine congrArg (fun f => (List.flatMap f (List.finRange g)).prod) (funext fun i => ?_)
    simp [block, letterMatrix, stabilised, commutatorLetters]
  have hlast : stabilised x (Sum.inl (Fin.last g)) = pairFst ∧
      stabilised x (Sum.inr (Fin.last g)) = pairSnd := by
    simp [stabilised, hC, slice_one]
  have hfirst : ∀ i : Fin g, stabilised x (Sum.inl i.castSucc) = matrixAt x (Sum.inl i) ∧
      stabilised x (Sum.inr i.castSucc) = matrixAt x (Sum.inr i) := fun i => by simp [stabilised]
  -- conjugation of the first generators does not move the last pair
  have hmove : ∀ (v : SurfaceTuple g) (X : M₂), X.trace = 0 →
      (∀ s, matrixAt v s = X * matrixAt x s - matrixAt x s * X) →
      stabilisedVariation x v (Sum.inl (Fin.last g)) = 0 ∧
        stabilisedVariation x v (Sum.inr (Fin.last g)) = 0 := by
    intro v X hX h
    have hv1 : ∀ i : Fin g,
        stabilisedVariation x v (Sum.inl i.castSucc) = X * stabilised x (Sum.inl i.castSucc) -
          stabilised x (Sum.inl i.castSucc) * X ∧
        stabilisedVariation x v (Sum.inr i.castSucc) = X * stabilised x (Sum.inr i.castSucc) -
          stabilised x (Sum.inr i.castSucc) * X := fun i => by
      obtain ⟨e1, e2⟩ := stabilisedVariation_castSucc x v i
      simp [e1, e2, h, hfirst i]
    have hadj : ∀ M : M₂, (X * M - M * X).adjugate = X * M.adjugate - M.adjugate * X := fun M => by
      rw [trace_fin_two] at hX
      ext p q
      fin_cases p <;> fin_cases q <;>
        simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
          dotProduct] <;> grobner
    refine stabilisedVariation_last x
      ⟨hdet, hC ▸ one_mem_sliceDomain⟩ v ?_
    suffices hU : ∀ l : List (Fin g),
        wordVariation (stabilised x) (stabilisedVariation x v)
            (l.flatMap fun i => block i.castSucc) =
          X * wordMatrix (stabilised x) (l.flatMap fun i => block i.castSucc) -
            wordMatrix (stabilised x) (l.flatMap fun i => block i.castSucc) * X by
      rw [hU, hM1]; simp
    intro l
    induction l with
    | nil => simp [wordVariation, wordMatrix]
    | cons i l ih =>
      have hb : wordVariation (stabilised x) (stabilisedVariation x v) (block i.castSucc) =
          X * wordMatrix (stabilised x) (block i.castSucc) -
            wordMatrix (stabilised x) (block i.castSucc) * X := by
        simp only [block, wordVariation, wordMatrix, letterMatrix, hv1 i, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, hadj]
        noncomm_ring
      rw [List.flatMap_cons, wordVariation_append, wordMatrix_append, hb, ih]
      noncomm_ring
  -- uniqueness at a zero variation
  have hzero : ∀ (v : SurfaceTuple g) (X : M₂), X.trace = 0 →
      (∀ s, stabilisedVariation x v s + (X * stabilised x s - stabilised x s * X) = 0) →
      v = 0 ∧ X = 0 := by
    intro v X hX h
    have hv : ∀ s, matrixAt v s = -X * matrixAt x s - matrixAt x s * -X := by
      rintro (i | i)
      · have := eq_neg_of_add_eq_zero_left (h (Sum.inl i.castSucc))
        rw [(stabilisedVariation_castSucc x v i).1, (hfirst i).1] at this
        rw [this]; noncomm_ring
      · have := eq_neg_of_add_eq_zero_left (h (Sum.inr i.castSucc))
        rw [(stabilisedVariation_castSucc x v i).2, (hfirst i).2] at this
        rw [this]; noncomm_ring
    obtain ⟨hA, hB⟩ := hmove v (-X) (by simp [hX]) hv
    have eA := h (Sum.inl (Fin.last g))
    have eB := h (Sum.inr (Fin.last g))
    rw [hA, hlast.1, zero_add] at eA
    rw [hB, hlast.2, zero_add] at eB
    have hX0 : X = 0 := by
      have a01 := congrFun (congrFun eA 0) 1
      have a10 := congrFun (congrFun eA 1) 0
      have b01 := congrFun (congrFun eB 0) 1
      simp [pairFst, pairSnd, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
        at a01 a10 b01
      rw [trace_fin_two] at hX
      ext p q
      fin_cases p <;> fin_cases q
      · show X 0 0 = 0
        linear_combination b01 / 2 + hX / 2
      · show X 0 1 = 0
        linear_combination (norm := (ring_nf; simp [Complex.I_sq])) (Complex.I / 2) * a01
      · show X 1 0 = 0
        linear_combination (norm := (ring_nf; simp [Complex.I_sq])) (-Complex.I / 2) * a10
      · show X 1 1 = 0
        linear_combination hX / 2 - b01 / 2
    refine ⟨funext fun s => Matrix.of.injective ?_, hX0⟩
    show matrixAt v s = 0
    simp [hv, hX0]
  -- existence
  let v₀ : SurfaceTuple g := Sum.elim (fun i => u (Sum.inl i.castSucc))
    (fun i => u (Sum.inr i.castSucc))
  have hv₀ : ∀ s, ((matrixAt x s).adjugate * matrixAt v₀ s).trace = 0 := by
    rintro (i | i)
    · have := hu (Sum.inl i.castSucc); rw [(hfirst i).1] at this; exact this
    · have := hu (Sum.inr i.castSucc); rw [(hfirst i).2] at this; exact this
  obtain ⟨hwdet, hwrel⟩ := stabilisedVariation_tangent x v₀ hdet hC hv₀
  set d : Gen g → M₂ := u - stabilisedVariation x v₀
  have hd1 : ∀ i : Fin g, d (Sum.inl i.castSucc) = 0 ∧ d (Sum.inr i.castSucc) = 0 := fun i => by
    obtain ⟨e1, e2⟩ := stabilisedVariation_castSucc x v₀ i
    simp only [d, Pi.sub_apply, e1, e2, sub_eq_zero]
    exact ⟨rfl, rfl⟩
  have hdb : wordVariation (stabilised x) d
      ((List.finRange g).flatMap fun i => block i.castSucc) = 0 := by
    induction List.finRange g with
    | nil => simp [wordVariation]
    | cons i l ih =>
      rw [List.flatMap_cons, wordVariation_append, ih, mul_zero, add_zero]
      simp [block, wordVariation, letterMatrix, hd1 i]
  have hdl : wordVariation (stabilised x) d (block (Fin.last g)) = 0 := by
    have h := wordVariation_sub (stabilised x) u (stabilisedVariation x v₀) (relatorWord g)
    rw [hrel, hwrel, sub_zero, relatorWord, wordVariation_append, hdb, hM1, zero_mul, zero_add,
      one_mul] at h
    exact h
  have hdt : ∀ s, ((stabilised x s).adjugate * d s).trace = 0 := fun s => by
    simp [d, mul_sub, hu, hwdet]
  simp only [block, wordVariation, wordMatrix, letterMatrix, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, mul_zero, add_zero, hlast] at hdl
  obtain ⟨X, hX, hA, hB⟩ := exists_conj_of_pair _ _ (hlast.1 ▸ hdt _) (hlast.2 ▸ hdt _) hdl
  let c : SurfaceTuple g := fun s => Matrix.of.symm (X * matrixAt x s - matrixAt x s * X)
  have hc : ∀ s, matrixAt c s = X * matrixAt x s - matrixAt x s * X := fun s => rfl
  obtain ⟨hcA, hcB⟩ := hmove c X hX hc
  have hlin : ∀ w w' s, stabilisedVariation x (w - w') s =
      stabilisedVariation x w s - stabilisedVariation x w' s := fun w w' s => by
    ext p q
    simp [stabilisedVariation, map_sub]
  have hmain : ∀ s, u s =
      stabilisedVariation x (v₀ - c) s + (X * stabilised x s - stabilised x s * X) := by
    intro s
    rw [hlin]
    rcases s with i | i <;> induction i using Fin.lastCases with
    | last =>
      first
      | (rw [hcA, hlast.1, ← hA]; simp [d])
      | (rw [hcB, hlast.2, ← hB]; simp [d])
    | cast i =>
      obtain ⟨e1, e2⟩ := stabilisedVariation_castSucc x v₀ i
      obtain ⟨f1, f2⟩ := stabilisedVariation_castSucc x c i
      first
      | (rw [e1, f1, hc, (hfirst i).1, sub_add_cancel]; rfl)
      | (rw [e2, f2, hc, (hfirst i).2, sub_add_cancel]; rfl)
  have htan : ∀ s, ((matrixAt x s).adjugate * matrixAt (v₀ - c) s).trace = 0 := fun s => by
    rw [show matrixAt (v₀ - c) s = matrixAt v₀ s - matrixAt c s from rfl, hc, mul_sub, mul_sub,
      trace_sub, trace_sub, hv₀, ← Matrix.mul_assoc, trace_mul_cycle, mul_adjugate,
      ← Matrix.mul_assoc, adjugate_mul, hdet]
    simp [hX]
  refine ⟨(v₀ - c, X), ⟨htan, hX, hmain⟩, ?_⟩
  rintro ⟨v, Y⟩ ⟨-, hY, hYu⟩
  obtain ⟨h0, h1⟩ := hzero (v - (v₀ - c)) (Y - X) (by rw [trace_sub, hY, hX, sub_zero]) fun s => by
    rw [hlin, sub_mul, mul_sub]
    have e := (hYu s).symm.trans (hmain s)
    rw [← sub_eq_zero] at e
    rw [← e]
    abel
  exact Prod.ext (sub_eq_zero.1 h0) (sub_eq_zero.1 h1)

end Chart

/-- The relator word of the surface of genus `n`. -/
def surfaceRelatorWord (n : ℕ) : List ((Fin n ⊕ Fin n) × Bool) :=
  (List.finRange n).flatMap fun i =>
    [(Sum.inl i, true), (Sum.inr i, true), (Sum.inl i, false), (Sum.inr i, false)]

/-- The letters of a tuple are those of the relator word. -/
theorem surfaceLetters_eq {n : ℕ} (y : SurfaceTuple n) :
    surfaceLetters y = (surfaceRelatorWord n).map (letterMatrix (matrixAt y)) := by
  rw [surfaceLetters, surfaceRelatorWord, List.map_flatMap, List.ofFn_eq_map, ← List.flatMap_def]
  simp [commutatorLetters, letterMatrix]

/-- The form of twisted representations is half the cup product along the relator. -/
theorem twistedCharacterForm_eq {n : ℕ} (y v w : SurfaceTuple n) :
    twistedCharacterForm n y v w =
      (1 / 2) * formSum (matrixAt y) (matrixAt v) (matrixAt w) (surfaceRelatorWord n) := by
  have hlen : (surfaceRelatorWord n).length = 4 * n := by
    simp [surfaceRelatorWord, List.length_flatMap]
    ring
  have key : ∀ (i : ℕ) (z : SurfaceTuple n), relatorCocycle i y z =
      wordCocycle (matrixAt y) (matrixAt z) ((surfaceRelatorWord n).take i) := by
    intro i z
    have hpre : ∀ u : SurfaceTuple n, Matrix.of (relatorPrefix i u) =
        wordMatrix (matrixAt u) ((surfaceRelatorWord n).take i) := fun u => by
      simp only [relatorPrefix, surfaceLetters_eq, wordMatrix, List.map_take]
      rfl
    have hl : HasDerivAt (fun t : ℂ => y + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add y
    have h0 : HasFDerivAt (relatorPrefix i) (fderiv ℂ (relatorPrefix i) y)
        (y + (0 : ℂ) • z) := by
      rw [zero_smul, add_zero]
      exact (differentiable_relatorPrefix i y).hasFDerivAt
    have h2 := fun a b => hasDerivAt_wordMatrix (fun t : ℂ => matrixAt (y + t • z)) (matrixAt z)
      (fun s c d => (((hasDerivAt_id' (0 : ℂ)).mul_const (z s c d)).const_add
        (y s c d)).congr_deriv (one_mul _)) ((surfaceRelatorWord n).take i) a b
    simp only [zero_smul, add_zero] at h2
    have hd : (Matrix.ofLinearEquiv ℂ) (fderiv ℂ (relatorPrefix i) y z) =
        wordVariation (matrixAt y) (matrixAt z) ((surfaceRelatorWord n).take i) := by
      ext a b
      refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 (h0.comp_hasDerivAt 0 hl) a) b).unique ?_
      have e : (fun t : ℂ => relatorPrefix i (y + t • z) a b) = fun t : ℂ =>
          wordMatrix (matrixAt (y + t • z)) ((surfaceRelatorWord n).take i) a b :=
        funext fun t => congrFun (congrFun (hpre (y + t • z)) a) b
      exact e ▸ h2 a b
    simp only [relatorCocycle, wordCocycle, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearMap.coe_coe, LinearMap.mulRight_apply, hd, hpre]
  simp only [twistedCharacterForm, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    smul_eq_mul, LinearMap.BilinForm.flip_apply, prefixPairing, LinearMap.compl₁₂_apply,
    LinearMap.compr₂_apply, LinearMap.mul_apply', Matrix.traceLinearMap_apply, key, formSum, hlen]

/-- The form is alternating on every tuple. -/
theorem twistedCharacterForm_isAlt (n : ℕ) (y : SurfaceTuple n) :
    (twistedCharacterForm n y).IsAlt := fun v => by
  simp [twistedCharacterForm, LinearMap.sum_apply]

/-- The anticommuting pair is a twisted representation of the torus. -/
theorem pair_twisted :
    commutatorProduct (Sum.elim (fun _ => Matrix.of.symm pairFst)
      (fun _ => Matrix.of.symm pairSnd) : SurfaceTuple 1) = -1 := by
  rw [commutatorProduct, surfaceLetters]
  change ([pairFst, pairSnd, pairFst.adjugate, pairSnd.adjugate] ++ ([] : List M₂)).prod = -1
  simp [pairFst, pairSnd, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every tuple of `SL₂(ℂ)` over the domain of the slice completes to a twisted representation:
the chart is the open set of these tuples. -/
theorem stabilise_twisted {g : ℕ} (x : SurfaceTuple g) (hd : ∀ s, (matrixAt x s).det = 1)
    (hC : commutatorProduct x ∈ sliceDomain) :
    stabilise x ∈ twistedRepresentations (g + 1) ∧ x ∈ twistedNeighbourhood g :=
  ⟨stabilise_mem_twistedRepresentations hd hC, hd, hC⟩

/-- At a twisted representation an infinitesimal conjugation pairs to zero with every tangent
vector: the form descends to the quotient by conjugation. -/
theorem twistedCharacterForm_conj {n : ℕ} (y : SurfaceTuple n)
    (hd : ∀ s, (matrixAt y s).det = 1) (hy : commutatorProduct y = -1) (c : M₂) (hc : c.trace = 0)
    (w : SurfaceTuple n) (hw : ∀ s, ((matrixAt y s).adjugate * matrixAt w s).trace = 0)
    (hw' : ∀ a b, fderiv ℂ (fun u : SurfaceTuple n => commutatorProduct u a b) y w = 0) :
    twistedCharacterForm n y (fun s p q => (c * matrixAt y s - matrixAt y s * c) p q) w = 0 := by
  set W := surfaceRelatorWord n with hW
  have hmat : ∀ u : SurfaceTuple n, wordMatrix (matrixAt u) W = commutatorProduct u := fun u => by
    rw [commutatorProduct, surfaceLetters_eq, wordMatrix]
  have hvar : wordVariation (matrixAt y) (matrixAt w) W = 0 := by
    ext a b
    have hl : HasDerivAt (fun t : ℂ => y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add y
    have h0 : HasFDerivAt (fun u : SurfaceTuple n => commutatorProduct u a b)
        (fderiv ℂ (fun u : SurfaceTuple n => commutatorProduct u a b) y) (y + (0 : ℂ) • w) := by
      rw [zero_smul, add_zero]
      exact (differentiable_commutatorProduct a b y).hasFDerivAt
    have h2 := hasDerivAt_wordMatrix (fun t : ℂ => matrixAt (y + t • w)) (matrixAt w)
      (fun s p q => (((hasDerivAt_id' (0 : ℂ)).mul_const (w s p q)).const_add
        (y s p q)).congr_deriv (one_mul _)) W a b
    simp only [zero_smul, add_zero, hmat] at h2
    have h3 : HasDerivAt (fun t : ℂ => commutatorProduct (y + t • w) a b)
        (fderiv ℂ (fun u : SurfaceTuple n => commutatorProduct u a b) y w) 0 :=
      (h0.comp_hasDerivAt 0 hl :)
    rw [h2.unique h3, hw' a b]
    rfl
  have hzero : (W.map fun l =>
      (c * (letterMatrix (matrixAt w) l * (letterMatrix (matrixAt y) l).adjugate)).trace +
      (c * ((letterMatrix (matrixAt y) l).adjugate * letterMatrix (matrixAt w) l)).trace).sum
        = 0 := by
    rw [hW, surfaceRelatorWord]
    induction List.finRange n with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, add_zero]
      have key : ∀ (m u : M₂), m.det = 1 → (m.adjugate * u).trace = 0 →
          u.adjugate * m = -(m.adjugate * u) ∧ m * u.adjugate = -(u * m.adjugate) := by
        intro m u hm hu
        have e := mul_adjugate_add m u
        rw [hu, zero_smul] at e
        refine ⟨?_, eq_neg_of_add_eq_zero_right e⟩
        have h1 := adjugate_mul m
        rw [hm, one_smul] at h1
        have e' := congrArg (fun n => m.adjugate * n * m) e
        simp only [mul_add, add_mul, mul_zero, zero_mul] at e'
        rw [show m.adjugate * (u * m.adjugate) * m = m.adjugate * (u * (m.adjugate * m)) by
          noncomm_ring, h1, mul_one, show m.adjugate * (m * u.adjugate) * m =
          (m.adjugate * m) * (u.adjugate * m) by noncomm_ring, h1, one_mul] at e'
        exact eq_neg_of_add_eq_zero_right e'
      obtain ⟨a1, a2⟩ := key _ _ (hd (Sum.inl i)) (hw _)
      obtain ⟨b1, b2⟩ := key _ _ (hd (Sum.inr i)) (hw _)
      simp [letterMatrix, adjugate_adjugate', a1, a2, b1, b2]
      ring
  rw [twistedCharacterForm_eq]
  have e : matrixAt (fun s p q => (c * matrixAt y s - matrixAt y s * c) p q : SurfaceTuple n) =
      fun s => c * matrixAt y s - matrixAt y s * c := rfl
  rw [e, formSum_conj (matrixAt y) hd (matrixAt w) c hc, hzero, wordCocycle, hmat, hy, hvar]
  simp

/-- Conjugating the tuple and both tangent vectors by an element of `SL₂(ℂ)` does not change the
form: with the previous test it is a form on the quotient by conjugation. -/
theorem twistedCharacterForm_conjugate {n : ℕ} (h : M₂) (hh : h.det = 1)
    (y v w : SurfaceTuple n) :
    twistedCharacterForm n (fun s p q => (h * matrixAt y s * h.adjugate) p q)
      (fun s p q => (h * matrixAt v s * h.adjugate) p q)
      (fun s p q => (h * matrixAt w s * h.adjugate) p q) = twistedCharacterForm n y v w := by
  let C : (Fin n ⊕ Fin n → M₂) → Fin n ⊕ Fin n → M₂ := fun z s => h * z s * h.adjugate
  have hl : h.adjugate * h = 1 := by rw [adjugate_mul, hh, one_smul]
  have hr : h * h.adjugate = 1 := by rw [mul_adjugate, hh, one_smul]
  have hmul : ∀ a b : M₂, h * a * h.adjugate * (h * b * h.adjugate) = h * (a * b) * h.adjugate :=
    fun a b => by
      rw [show h * a * h.adjugate * (h * b * h.adjugate) =
        h * a * (h.adjugate * h) * b * h.adjugate by noncomm_ring, hl]
      noncomm_ring
  have hlet : ∀ z l, letterMatrix (C z) l = h * letterMatrix z l * h.adjugate := fun z l => by
    rcases l with ⟨s, _ | _⟩
    · simp [letterMatrix, C, adjugate_mul_distrib, adjugate_adjugate', mul_assoc]
    · simp [letterMatrix, C]
  have hword : ∀ z (L : List ((Fin n ⊕ Fin n) × Bool)),
      wordMatrix (C z) L = h * wordMatrix z L * h.adjugate := fun z L => by
    induction L with
    | nil => simp [wordMatrix, hr]
    | cons l L ih =>
      simp only [wordMatrix, List.map_cons, List.prod_cons] at ih ⊢
      rw [hlet, ih, hmul]
  have hvar : ∀ z u (L : List ((Fin n ⊕ Fin n) × Bool)),
      wordVariation (C z) (C u) L = h * wordVariation z u L * h.adjugate := fun z u L => by
    induction L with
    | nil => simp [wordVariation]
    | cons l L ih =>
      simp only [wordVariation]
      rw [hlet, hlet, ih, hword, hmul, hmul, mul_add, add_mul]
  have hcoc : ∀ z u (L : List ((Fin n ⊕ Fin n) × Bool)),
      wordCocycle (C z) (C u) L = h * wordCocycle z u L * h.adjugate := fun z u L => by
    simp only [wordCocycle]
    rw [hvar, hword, show (h * wordMatrix z L * h.adjugate).adjugate =
      h * (wordMatrix z L).adjugate * h.adjugate by
        simp [adjugate_mul_distrib, adjugate_adjugate', mul_assoc], hmul]
  have htr : ∀ a b : M₂, (h * a * h.adjugate * (h * b * h.adjugate)).trace = (a * b).trace :=
    fun a b => by rw [hmul, trace_mul_comm, ← mul_assoc, hl, one_mul]
  rw [twistedCharacterForm_eq, twistedCharacterForm_eq]
  change _ * formSum (C (matrixAt y)) (C (matrixAt v)) (C (matrixAt w)) _ = _
  simp only [formSum, hcoc, htr]

/-- On the torus the formula gives the intersection pairing with values in `sl₂(ℂ)`: at the
trivial tuple the nilpotent vectors `e₁₂` at `A` and `e₂₁` at `B` have value `1`. -/
theorem twistedCharacterForm_torus :
    twistedCharacterForm 1 (fun _ => (1 : M₂))
      (Sum.elim (fun _ => !![0, 1; 0, 0]) 0) (Sum.elim 0 fun _ => !![0, 0; 1, 0]) = 1 := by
  let x : SurfaceTuple 1 := fun _ a b => (1 : M₂) a b
  let v : SurfaceTuple 1 := Sum.elim (fun _ a b => (!![0, 1; 0, 0] : M₂) a b) 0
  let w : SurfaceTuple 1 := Sum.elim 0 (fun _ a b => (!![0, 0; 1, 0] : M₂) a b)
  change twistedCharacterForm 1 x v w = 1
  have hx : ∀ s, matrixAt x s = 1 := fun s => rfl
  have hv : matrixAt v (Sum.inl 0) = !![0, 1; 0, 0] ∧ matrixAt v (Sum.inr 0) = 0 := ⟨rfl, rfl⟩
  have hw : matrixAt w (Sum.inl 0) = 0 ∧ matrixAt w (Sum.inr 0) = !![0, 0; 1, 0] := ⟨rfl, rfl⟩
  have hword : surfaceRelatorWord 1 = [(Sum.inl 0, true), (Sum.inr 0, true), (Sum.inl 0, false),
      (Sum.inr 0, false)] := rfl
  rw [twistedCharacterForm_eq, hword]
  simp [formSum, Finset.sum_range_succ, wordCocycle, wordMatrix, wordVariation,
    letterMatrix, hx, hv, hw, adjugate_fin_two, trace_fin_two]
  norm_num

/-- On every class of the chart the form of the twisted character variety is non-degenerate: a
tangent vector of the chart which pairs to zero with all of them after stabilisation vanishes. -/
theorem twistedCharacterForm_nondegenerate {g : ℕ} (x : SurfaceTuple g)
    (hx : x ∈ twistedNeighbourhood g) (v : SurfaceTuple g)
    (hv : ∀ s, (matrixAt v s * (matrixAt x s).adjugate).trace = 0)
    (h : ∀ w : SurfaceTuple g, (∀ s, (matrixAt w s * (matrixAt x s).adjugate).trace = 0) →
      twistedCharacterForm (g + 1) (stabilise x) (fderiv ℂ stabilise x v)
        (fderiv ℂ stabilise x w) = 0) : v = 0 :=
  twistedSurfaceForm_separatingLeft hx hv fun w hw => h w hw

/-- The form of the twisted character variety is closed on every holomorphic family of classes of
the chart. -/
theorem twistedCharacterForm_closed {g : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {σ : E → SurfaceTuple g} {U : Set E} (hU : IsOpen U)
    (hσ : AnalyticOnNhd ℂ σ U) (hσU : Set.MapsTo σ U (twistedNeighbourhood g)) {x : E} (hx : x ∈ U)
    (u v w : E) :
    let pull := fun (a b : E) (y : E) => twistedCharacterForm (g + 1) (stabilise (σ y))
      (fderiv ℂ stabilise (σ y) (fderiv ℂ σ y a)) (fderiv ℂ stabilise (σ y) (fderiv ℂ σ y b))
    fderiv ℂ (pull v w) x u + fderiv ℂ (pull w u) x v + fderiv ℂ (pull u v) x w = 0 :=
  twistedSurfaceForm_closed hU hσ hσU hx u v w

/-- At a representation of the surface in `SU(2)`, with the anticommuting last pair, the form of
the twisted character variety is minus the pairing of Goldman. -/
theorem twistedCharacterForm_eq_goldmanPairing {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}
    (hab : SU2Rep.IsStandardGenerators a b) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (u v : SU2Rep.cocycles ρ) :
    SU2Rep.goldmanPairing hab ρ u v = -(twistedCharacterForm (g + 1)
      (stabilise fun s => (ρ (Sum.elim a b s)).1)
      (fderiv ℂ stabilise (fun s => (ρ (Sum.elim a b s)).1)
        fun s => u.1 (Sum.elim a b s) * (ρ (Sum.elim a b s)).1)
      (fderiv ℂ stabilise (fun s => (ρ (Sum.elim a b s)).1)
        fun s => v.1 (Sum.elim a b s) * (ρ (Sum.elim a b s)).1)).re :=
  twistedSurfaceForm_eq_goldmanPairing hab ρ u v

/-- The representations of a handlebody, `Aᵢ = 1`, are isotropic for the form of the twisted
character variety of the stabilised surface. -/
theorem twistedCharacterForm_handlebody {g : ℕ} (x v w : SurfaceTuple g)
    (ha : ∀ i, matrixAt x (Sum.inl i) = 1) (hb : ∀ i, (matrixAt x (Sum.inr i)).det = 1)
    (hva : ∀ i, matrixAt v (Sum.inl i) = 0) (hwa : ∀ i, matrixAt w (Sum.inl i) = 0)
    (hvb : ∀ i, ((matrixAt x (Sum.inr i)).adjugate * matrixAt v (Sum.inr i)).trace = 0)
    (hwb : ∀ i, ((matrixAt x (Sum.inr i)).adjugate * matrixAt w (Sum.inr i)).trace = 0) :
    twistedCharacterForm (g + 1) (stabilise x) (fderiv ℂ stabilise x v)
      (fderiv ℂ stabilise x w) = 0 :=
  twistedSurfaceForm_handlebody x v w ha hb hva hwa hvb hwb


open Filter Topology in
/-- The form of the chart is the form of the twisted character variety at the class of the
representative: a tangent vector of the chart is carried to a tangent vector of the twisted
representations, determinants one and relator `-1` to first order, and the value is that of
`twistedCharacterForm` there, also after an infinitesimal conjugation of the first vector. -/
theorem twistedSurfaceForm_eq_characterForm_of_class {g : ℕ} (x : SurfaceTuple g)
    (hx : x ∈ twistedNeighbourhood g) (v w : SurfaceTuple g)
    (hw : ∀ s, ((matrixAt x s).adjugate * matrixAt w s).trace = 0) (c : M₂) (hc : c.trace = 0) :
    ((∀ s, ((matrixAt (stabilise x) s).adjugate *
        matrixAt (fderiv ℂ stabilise x w) s).trace = 0) ∧
      ∀ a b, fderiv ℂ (fun u : SurfaceTuple (g + 1) => commutatorProduct u a b) (stabilise x)
        (fderiv ℂ stabilise x w) = 0) ∧
    twistedCharacterForm (g + 1) (stabilise x)
      (fderiv ℂ stabilise x v +
        fun s p q => (c * matrixAt (stabilise x) s - matrixAt (stabilise x) s * c) p q)
      (fderiv ℂ stabilise x w) = twistedSurfaceForm stabilise x v w := by
  let γ : ℂ → SurfaceTuple g := fun t => translate x (t • leftCoord x w)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ w 0 := by
    have hl : HasDerivAt (fun t : ℂ => t • leftCoord x w) (leftCoord x w) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (leftCoord x w)
    exact (((hasFDerivAt_translate x).comp_hasDerivAt_of_eq (0 : ℂ) hl (zero_smul ℂ _).symm
      ).congr_deriv (leftTangent_leftCoord (y := x) (hx.1) hw) :)
  have hd : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, (matrixAt (γ t) s).det = 1 :=
    eventually_det_translate (y := fun _ => x) (continuous_id.smul continuous_const).continuousAt
      (zero_smul ℂ _) (Eventually.of_forall fun _ => hx.1)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ twistedNeighbourhood g := by
    have hcont : ContinuousAt (fun t => commutatorProduct (γ t)) 0 :=
      ((continuous_matrix fun a b => (differentiable_commutatorProduct a b).continuous)
        |>.continuousAt).comp hγ.continuousAt
    filter_upwards [hd, hcont.eventually (isOpen_sliceDomain.mem_nhds (by simpa [hγ0] using hx.2))]
      with t h1 h2 using ⟨h1, h2⟩
  have hS : HasDerivAt (fun t => stabilise (γ t)) (fderiv ℂ stabilise x w) 0 := by
    have h : HasFDerivAt stabilise (fderiv ℂ stabilise x) (γ 0) := by
      rw [hγ0]
      exact (differentiableAt_stabilise hx.2).hasFDerivAt
    exact (h.comp_hasDerivAt (0 : ℂ) hγ :)
  have hSe : ∀ s a b, HasDerivAt (fun t => matrixAt (stabilise (γ t)) s a b)
      (matrixAt (fderiv ℂ stabilise x w) s a b) 0 := fun s a b =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 hS s) a) b
  have htan : (∀ s, ((matrixAt (stabilise x) s).adjugate *
        matrixAt (fderiv ℂ stabilise x w) s).trace = 0) ∧
      ∀ a b, fderiv ℂ (fun u : SurfaceTuple (g + 1) => commutatorProduct u a b) (stabilise x)
        (fderiv ℂ stabilise x w) = 0 := by
    refine ⟨fun s => ?_, fun a b => ?_⟩
    · have h2 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq
        (f₁ := fun t => (matrixAt (stabilise (γ t)) s).det) <| by
          filter_upwards [hmem] with t ht using (stabilise_mem_twistedRepresentations ht.1 ht.2).1 s
      have h3 : HasDerivAt (fun t => (matrixAt (stabilise (γ t)) s).det)
          (((matrixAt (stabilise x) s).adjugate *
            matrixAt (fderiv ℂ stabilise x w) s).trace) 0 := by
        simp only [det_fin_two]
        refine (((hSe s 0 0).fun_mul (hSe s 1 1)).fun_sub
          ((hSe s 0 1).fun_mul (hSe s 1 0))).congr_deriv ?_
        simp [hγ0, trace_fin_two, adjugate_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        ring
      exact h3.unique h2
    · have hC : HasFDerivAt (fun u : SurfaceTuple (g + 1) => commutatorProduct u a b)
          (fderiv ℂ (fun u : SurfaceTuple (g + 1) => commutatorProduct u a b) (stabilise x))
          (stabilise (γ 0)) := by
        rw [hγ0]
        exact (differentiable_commutatorProduct a b _).hasFDerivAt
      have h2 := (hasDerivAt_const (0 : ℂ) ((-1 : M₂) a b)).congr_of_eventuallyEq
        (f₁ := fun t => commutatorProduct (stabilise (γ t)) a b) <| by
          filter_upwards [hmem] with t ht
          rw [(stabilise_mem_twistedRepresentations ht.1 ht.2).2]
      exact (hC.comp_hasDerivAt (0 : ℂ) hS :).unique h2
  refine ⟨htan, ?_⟩
  obtain ⟨hy, hy'⟩ := stabilise_mem_twistedRepresentations hx.1 hx.2
  rw [map_add, LinearMap.add_apply, twistedCharacterForm_conj _ hy hy' c hc _ htan.1 htan.2,
    add_zero]
  rfl


/-- The representative of a representation of the standard handlebody is the representation with
every `Aᵢ = 1` and the pair of the torus `!![i, 0; 0, -i]`, `!![0, 1; -1, 0]` last: the inclusion
of the representations of the handlebody in those of the stabilised surface. -/
theorem stabilise_handlebody {g : ℕ} (x : SurfaceTuple g)
    (ha : ∀ i, matrixAt x (Sum.inl i) = 1) (hb : ∀ i, (matrixAt x (Sum.inr i)).det = 1) :
    matrixAt (stabilise x) = Sum.elim (Fin.snoc (fun _ => 1) pairFst)
      (Fin.snoc (fun i => matrixAt x (Sum.inr i)) pairSnd) := by
  have hC : commutatorProduct x = 1 := by
    rw [commutatorProduct, surfaceLetters, List.prod_flatten]
    refine List.prod_eq_one fun m hm => ?_
    simp only [List.mem_map, List.mem_ofFn] at hm
    obtain ⟨-, ⟨i, rfl⟩, rfl⟩ := hm
    simp [commutatorLetters, ha, mul_adjugate, hb]
  funext s
  rcases s with i | i <;> induction i using Fin.lastCases with
  | last => simp [matrixAt, stabilise, hC, slice_one]
  | cast k =>
    first
      | (simp [matrixAt, stabilise]; exact ha k)
      | simp [matrixAt, stabilise]

/-- The anticommuting pair is a twisted representation of the torus. -/
theorem pair_mem_twistedRepresentations :
    (Sum.elim (fun _ => Matrix.of.symm pairFst) (fun _ => Matrix.of.symm pairSnd) :
      SurfaceTuple 1) ∈ twistedRepresentations 1 := by
  refine ⟨fun s => ?_, pair_twisted⟩
  rcases s with i | i <;> simp [matrixAt, pairFst, pairSnd, det_fin_two]

/-- The trivial tuple is not twisted. -/
theorem trivial_notMem_twistedRepresentations (n : ℕ) :
    (fun _ => (1 : M₂) : SurfaceTuple n) ∉ twistedRepresentations n := fun h => by
  have h1 : commutatorProduct (fun _ => (1 : M₂) : SurfaceTuple n) = 1 := by
    refine List.prod_eq_one fun m hm => ?_
    have hI : ∀ s, matrixAt (fun _ => (1 : M₂) : SurfaceTuple n) s = 1 := fun s => rfl
    simp [surfaceLetters, commutatorLetters, hI] at hm
    tauto
  have h2 := congrFun (congrFun (h1.symm.trans h.2) 0) 0
  norm_num at h2

/-- The pair `2 pairFst, pairSnd / 2` has product `-1` with adjugates for inverses, but is no
pair in `SL₂(ℂ)`. -/
theorem scaledPair_notMem_twistedRepresentations :
    commutatorProduct (Sum.elim (fun _ => Matrix.of.symm ((2 : ℂ) • pairFst))
      (fun _ => Matrix.of.symm ((1 / 2 : ℂ) • pairSnd)) : SurfaceTuple 1) = -1 ∧
    (Sum.elim (fun _ => Matrix.of.symm ((2 : ℂ) • pairFst))
      (fun _ => Matrix.of.symm ((1 / 2 : ℂ) • pairSnd)) : SurfaceTuple 1) ∉
        twistedRepresentations 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [commutatorProduct, surfaceLetters]
    change ([(2 : ℂ) • pairFst, (1 / 2 : ℂ) • pairSnd, ((2 : ℂ) • pairFst).adjugate,
      ((1 / 2 : ℂ) • pairSnd).adjugate] ++ ([] : List M₂)).prod = -1
    simp [pairFst, pairSnd, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq]
  · have h1 := h.1 (Sum.inl 0)
    simp [matrixAt, pairFst, det_fin_two] at h1
    ring_nf at h1
    norm_num [Complex.I_sq] at h1

/-- **The twisted character variety of the torus is one point**: a twisted representation of the
torus is conjugate to the anticommuting pair. -/
theorem exists_conj_pair_of_mem_twistedRepresentations {y : SurfaceTuple 1}
    (hy : y ∈ twistedRepresentations 1) :
    ∃ K : M₂, K.det = 1 ∧ matrixAt y (Sum.inl 0) = K * pairFst * K.adjugate ∧
      matrixAt y (Sum.inr 0) = K * pairSnd * K.adjugate := by
  set A := matrixAt y (Sum.inl 0) with hA
  set B := matrixAt y (Sum.inr 0) with hB
  have hdA : A.det = 1 := hy.1 _
  have hdB : B.det = 1 := hy.1 _
  have hc : A * B * A.adjugate * B.adjugate = -1 := by
    have h := hy.2
    rw [commutatorProduct, surfaceLetters] at h
    simpa [commutatorLetters, ← mul_assoc, List.ofFn_succ] using h
  have hab : A * B = -(B * A) := by
    have h := congrArg (fun M => M * B * A) hc
    simp only [neg_mul, one_mul] at h
    rw [mul_assoc (A * B * A.adjugate) B.adjugate B, adjugate_mul, hdB, one_smul, mul_one,
      mul_assoc (A * B) A.adjugate A, adjugate_mul, hdA, one_smul, mul_one] at h
    exact h
  have e00 := congrFun (congrFun hab 0) 0
  have e01 := congrFun (congrFun hab 0) 1
  have e10 := congrFun (congrFun hab 1) 0
  have e11 := congrFun (congrFun hab 1) 1
  simp [mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  rw [det_fin_two] at hdA hdB
  -- the traces vanish
  have htA : A 0 0 + A 1 1 = 0 := by grind
  have htB : B 0 0 + B 1 1 = 0 := by grind
  -- an eigenvector `v` of `A` with eigenvalue `i`
  obtain ⟨p, q, hv, h1, h2⟩ : ∃ p q : ℂ, (p ≠ 0 ∨ q ≠ 0) ∧
      A 0 0 * p + A 0 1 * q = Complex.I * p ∧ A 1 0 * p + A 1 1 * q = Complex.I * q := by
    by_cases h : A 0 0 + Complex.I = 0 ∧ A 1 0 = 0
    · refine ⟨A 0 1, A 1 1 + Complex.I, Or.inr fun h' => ?_, ?_, ?_⟩
      · have : (2 : ℂ) * Complex.I = 0 := by linear_combination h.1 + h' - htA
        simp at this
      · linear_combination A 0 1 * htA
      · linear_combination -hdA + A 1 1 * htA - Complex.I_sq
    · refine ⟨A 0 0 + Complex.I, A 1 0, not_and_or.1 h, ?_, ?_⟩
      · linear_combination -hdA - Complex.I_sq + A 0 0 * htA
      · linear_combination A 1 0 * htA
  let P : M₂ := !![p, -(B 0 0 * p + B 0 1 * q); q, -(B 1 0 * p + B 1 1 * q)]
  have hPA : A * P = P * pairFst := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, pairFst, mul_apply, Fin.sum_univ_two] <;> grind
  have hPB : B * P = P * pairSnd := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, pairSnd, mul_apply, Fin.sum_univ_two] <;> grind
  have hP : P.det ≠ 0 := fun h => by
    rw [det_fin_two] at h
    simp [P] at h
    rcases hv with hp | hq
    · grind [Complex.I_ne_zero]
    · grind [Complex.I_ne_zero]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (P.det⁻¹) two_pos
  have hK : (s • P).det = 1 := by
    rw [det_smul, Fintype.card_fin, hs, inv_mul_cancel₀ hP]
  refine ⟨s • P, hK, ?_, ?_⟩
  · rw [smul_mul_assoc, ← hPA, ← mul_smul_comm, mul_assoc, mul_adjugate, hK, one_smul, mul_one]
  · rw [smul_mul_assoc, ← hPB, ← mul_smul_comm, mul_assoc, mul_adjugate, hK, one_smul, mul_one]

/-- On the family of unipotent pairs `!![1, t; 0, 1]`, `!![1, 0; s, 1]` of the torus the two
parameters pair to `1` at the origin. -/
theorem twistedSurfaceForm_unipotentPencil :
    twistedSurfaceForm (fun p : ℂ × ℂ => (Sum.elim (fun _ a b => (!![1, p.1; 0, 1] : M₂) a b)
        (fun _ a b => (!![1, 0; p.2, 1] : M₂) a b) : SurfaceTuple 1)) 0 (1, 0) (0, 1) = 1 := by
  let o : SurfaceTuple 1 := fun _ a b => (1 : M₂) a b
  let v : SurfaceTuple 1 := Sum.elim (fun _ a b => (!![0, 1; 0, 0] : M₂) a b) 0
  let w : SurfaceTuple 1 := Sum.elim 0 (fun _ a b => (!![0, 0; 1, 0] : M₂) a b)
  have e : (fun p : ℂ × ℂ => (Sum.elim (fun _ a b => (!![1, p.1; 0, 1] : M₂) a b)
      (fun _ a b => (!![1, 0; p.2, 1] : M₂) a b) : SurfaceTuple 1)) =
        fun p => o + (p.1 • v + p.2 • w) := by
    funext p s a b
    rcases s with i | i <;> fin_cases a <;> fin_cases b <;> simp [o, v, w]
  have hd : HasFDerivAt (fun p : ℂ × ℂ => o + (p.1 • v + p.2 • w))
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight v + (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight w)
      0 :=
    ((hasFDerivAt_fst.smul_const v).add (hasFDerivAt_snd.smul_const w)).const_add o
  have h : twistedCharacterForm 1 o v w = 1 := twistedCharacterForm_torus
  rw [e]
  simp [twistedSurfaceForm, hd.fderiv, h]

/-- Read through the tuples themselves the form is that of the twisted character variety. -/
theorem twistedSurfaceForm_id {n : ℕ} (y v w : SurfaceTuple n) :
    twistedSurfaceForm (fun z : SurfaceTuple n => z) y v w = twistedCharacterForm n y v w := by
  simp [twistedSurfaceForm]

/-- The form is natural in the family: a change of parameters pulls it back. -/
theorem twistedSurfaceForm_comp {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {σ : E → SurfaceTuple n} {τ : F → E} {x : F}
    (hσ : DifferentiableAt ℂ σ (τ x)) (hτ : DifferentiableAt ℂ τ x) (v w : F) :
    twistedSurfaceForm (σ ∘ τ) x v w =
      twistedSurfaceForm σ (τ x) (fderiv ℂ τ x v) (fderiv ℂ τ x w) := by
  simp [twistedSurfaceForm, fderiv_comp x hσ hτ]

end

end FarTopology.SkeinFloer.TwistedSurfaceTests
