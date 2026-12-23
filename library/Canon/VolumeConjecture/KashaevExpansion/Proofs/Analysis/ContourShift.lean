/-
Shift of the integrals over cells of a lattice to an affine graph over them in imaginary directions.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Cell
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Shifting the cells by an affine imaginary height

Let `y x = v + A (x - x₀)`.  The integral of a holomorphic `F dz` over a union of cells changes,
when the cells are moved to the graph `x ↦ x + i y x`, by integrals over the outer facets times
the segment of the shift: on the product of a cell with `[0, 1]` the pullback of `F dz` by
`(s, x) ↦ x + i s y x` is closed, and the common facets of two cells cancel.  Closedness is
Jacobi's formula for the derivative of `det (1 + i s A)`.

## Main results

* `VolumeConjecture.Expansion.hasDerivAt_det_one_add_smul`: Jacobi's formula on a line.
* `VolumeConjecture.Expansion.norm_integral_affineShift_sub_le`: the bound of the change.
-/

noncomputable section

open Set MeasureTheory Matrix

namespace VolumeConjecture.Expansion

variable {n : ℕ} {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} {N : ℕ} {v x₀ : Fin n → ℝ}
  {A : Matrix (Fin n) (Fin n) ℝ}

/-- **Jacobi's formula** on the line `1 + t B`. -/
theorem hasDerivAt_det_one_add_smul (B : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    HasDerivAt (fun s : ℂ => (1 + s • B).det) (Matrix.trace ((1 + t • B).adjugate * B)) t := by
  classical
  simp only [det_apply']
  have hentry : ∀ a b : Fin n, HasDerivAt (fun s : ℂ => (1 + s • B) a b) (B a b) t := fun a b => by
    simpa using ((hasDerivAt_id t).mul_const (B a b)).const_add ((1 : Matrix _ _ ℂ) a b)
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun σ (_ : σ ∈ Finset.univ) =>
    (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n))) fun i _ =>
      hentry ((σ : Equiv.Perm (Fin n)) i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  refine h.congr_deriv ?_
  have e : ∀ i, ((1 + t • B).adjugate * B) i i = ((1 + t • B).updateCol i fun a => B a i).det :=
    fun i => by rw [← cramer_apply, cramer_eq_adjugate_mulVec]; rfl
  simp only [Matrix.trace, diag, e, det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), updateCol_self,
    mul_comm (B _ i)]
  refine congrArg _ (congrArg (· * B (σ i) i) (Finset.prod_congr rfl fun b hb => ?_))
  rw [updateCol_ne (Finset.ne_of_mem_erase hb)]

/-- The height `v + A (x - x₀)` over the point `x`. -/
def shiftHeight (v x₀ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  v + A *ᵥ (x - x₀)

/-- The derivative `1 + i s A` of the shift of parameter `s`. -/
def shiftMatrix (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + ((s : ℂ) * Complex.I) • A.map Complex.ofReal

/-- The coefficient of the closed form on a side orthogonal to the axis `j`. -/
def shiftFlux (F : (Fin n → ℂ) → ℂ) (v x₀ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n)
    (s : ℝ) (x : Fin n → ℝ) : ℂ :=
  ((shiftMatrix A s).adjugate *ᵥ fun i => Complex.I * shiftHeight v x₀ A x i) j *
    F (complexPoint x (s • shiftHeight v x₀ A x))

/-- Jacobi's formula for the shift of parameter `s`. -/
theorem hasDerivAt_det_shiftMatrix (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    HasDerivAt (fun s => (shiftMatrix A s).det)
      (Matrix.trace ((shiftMatrix A s).adjugate * (Complex.I • A.map Complex.ofReal))) s := by
  simpa [shiftMatrix, mul_smul] using
    (hasDerivAt_det_one_add_smul (Complex.I • A.map Complex.ofReal) (s : ℂ)).comp_ofReal

/-- The entries of the adjugate are differentiable in the parameter. -/
theorem differentiable_adjugate_shiftMatrix (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    Differentiable ℝ fun s => (shiftMatrix A s).adjugate j i := by
  simp only [adjugate_apply, det_apply']
  refine Differentiable.fun_sum fun σ _ => (Differentiable.fun_finsetProd fun b _ => ?_).const_mul _
  rcases eq_or_ne (σ b) i with h | h
  · simp [h]
  · simp only [updateRow_ne h, shiftMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop

/-- The least corner of the prism over a cell. -/
def prismLower (N : ℕ) (k : Fin n → ℤ) : Fin (n + 1) → ℝ :=
  Fin.cons 0 fun i => (k i : ℝ) / N

/-- The greatest corner of the prism over a cell. -/
def prismUpper (N : ℕ) (k : Fin n → ℤ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 fun i => ((k i : ℝ) + 1) / N

/-- The points of the prism over a cell. -/
theorem mem_prism_iff {k : Fin n → ℤ} {z : Fin (n + 1) → ℝ} :
    z ∈ Icc (prismLower N k) (prismUpper N k) ↔ z 0 ∈ Icc (0 : ℝ) 1 ∧ Fin.tail z ∈ cell N k := by
  simp only [cell, prismLower, prismUpper, mem_Icc, Pi.le_def, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.tail]
  tauto

/-- The corners of a prism are in order. -/
theorem prismLower_le_prismUpper (N : ℕ) (k : Fin n → ℤ) : prismLower N k ≤ prismUpper N k := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [prismLower, prismUpper]
  · simp only [prismLower, prismUpper, Fin.cons_succ]
    gcongr
    linarith

/-- The domain of the integral over a side of the prism. -/
def prismSide (N : ℕ) (j : Fin n) (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Icc (prismLower N k ∘ j.succ.succAbove) (prismUpper N k ∘ j.succ.succAbove)

/-- The integral of `g s x` over the side of the prism on the lower facet orthogonal to the
axis `j`. -/
def sideIntegral (g : ℝ → (Fin n → ℝ) → ℂ) (N : ℕ) (j : Fin n) (k : Fin n → ℤ) : ℂ :=
  ∫ x in prismSide N j k,
    g ((j.succ.insertNth ((k j : ℝ) / N) x : Fin (n + 1) → ℝ) 0)
      (Fin.tail (j.succ.insertNth ((k j : ℝ) / N) x : Fin (n + 1) → ℝ))

/-- The side over the upper facet is the side over the lower facet of the next cell. -/
theorem prismSide_add_single (N : ℕ) (j : Fin n) (k : Fin n → ℤ) :
    prismSide N j (k + Pi.single j 1) = prismSide N j k := by
  have h : ∀ (i : Fin n), (i.succ : Fin (n + 1)) ≠ j.succ →
      (k + Pi.single j 1 : Fin n → ℤ) i = k i :=
    fun i hi => by simp [Pi.single_eq_of_ne fun h : i = j => hi (h ▸ rfl)]
  have key : ∀ (c : ℝ) (f : ℤ → ℝ),
      Fin.cons (α := fun _ => ℝ) c (fun i => f ((k + Pi.single j 1 : Fin n → ℤ) i)) ∘
          j.succ.succAbove =
        Fin.cons (α := fun _ => ℝ) c (fun i => f (k i)) ∘ j.succ.succAbove := by
    intro c f
    funext i
    simp only [Function.comp_apply]
    have hne := Fin.succAbove_ne j.succ i
    generalize j.succ.succAbove i = l at hne
    refine Fin.cases (fun _ => ?_) (fun m hm => ?_) l hne
    · simp
    · simp only [Fin.cons_succ, h m hm]
  simp only [prismSide, prismLower, prismUpper]
  rw [key 0 fun m => (m : ℝ) / N, key 1 fun m => ((m : ℝ) + 1) / N]

/-- A side of a prism has measure `N / Nⁿ`. -/
theorem volume_real_prismSide (hN : 0 < N) (j : Fin n) (k : Fin n → ℤ) :
    volume.real (prismSide N j k) = (N : ℝ) / (N : ℝ) ^ n := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [Measure.real, prismSide, Function.comp_def]
  rw [Real.volume_Icc_pi_toReal fun i => prismLower_le_prismUpper N k _]
  have h := Fin.prod_univ_succAbove (fun i => prismUpper N k i - prismLower N k i) j.succ
  rw [Fin.prod_univ_succ] at h
  simp only [prismUpper, prismLower, Fin.cons_zero, Fin.cons_succ, sub_zero, one_mul, ← sub_div,
    add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h ⊢
  field_simp at h ⊢
  rw [← h, mul_assoc, ← mul_pow, one_div_mul_cancel hN', one_pow, mul_one]

/-- The change of the integral over one cell is the sum of the integrals over the sides of the
prism. -/
theorem integral_cell_affineShift_sub (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (k : Fin n → ℤ)
    (hmem : ∀ x ∈ cell N k, ∀ s ∈ Icc (0 : ℝ) 1,
      complexPoint x (s • shiftHeight v x₀ A x) ∈ U) :
    (shiftMatrix A 1).det * (∫ x in cell N k, F (complexPoint x (shiftHeight v x₀ A x))) -
        ∫ x in cell N k, F (complexPoint x 0) =
      ∑ j, (sideIntegral (shiftFlux F v x₀ A j) N j (k + Pi.single j 1) -
        sideIntegral (shiftFlux F v x₀ A j) N j k) := by
  set a := prismLower N k
  set b := prismUpper N k
  let y : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun z => shiftHeight v x₀ A (Fin.tail z)
  let Φ : (Fin (n + 1) → ℝ) → Fin n → ℂ := fun z => complexPoint (Fin.tail z) (z 0 • y z)
  let w : (Fin (n + 1) → ℝ) → Fin n → ℂ := fun z i => Complex.I * y z i
  let col : ℝ → Fin n → Fin n → ℂ := fun s j i => shiftMatrix A s i j
  let G : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ :=
    Fin.cons (fun z => (shiftMatrix A (z 0)).det * F (Φ z))
      fun j z => -shiftFlux F v x₀ A j (z 0) (Fin.tail z)
  have hin : ∀ z ∈ Icc a b, Φ z ∈ U := fun z hz => by
    obtain ⟨h0, ht⟩ := mem_prism_iff.1 hz
    exact hmem _ ht _ h0
  have hΦd : Differentiable ℝ Φ := by
    refine differentiable_pi.2 fun i => ?_
    simp only [Φ, y, complexPoint_apply, shiftHeight, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mulVec, dotProduct, Pi.sub_apply, Fin.tail]
    fun_prop
  have hFΦ : ∀ z ∈ Icc a b, DifferentiableAt ℝ (fun z => F (Φ z)) z := fun z hz =>
    ((hF.differentiableAt (hU.mem_nhds (hin z hz))).restrictScalars ℝ).comp z (hΦd z)
  have hGd : ∀ z ∈ Icc a b, ∀ i, DifferentiableAt ℝ (G i) z := fun z hz i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (((hasDerivAt_det_shiftMatrix A (z 0)).differentiableAt).comp z
        (differentiableAt_apply (𝕜 := ℝ) 0 z)).mul (hFΦ z hz)
    · simp only [G, Fin.cons_succ, shiftFlux, mulVec, dotProduct]
      refine (DifferentiableAt.mul (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.mul
        ((differentiable_adjugate_shiftMatrix A j i (z 0)).comp z
          (differentiableAt_apply (𝕜 := ℝ) 0 z)) ?_) (hFΦ z hz)).neg
      simp only [shiftHeight, Pi.add_apply, mulVec, dotProduct, Pi.sub_apply, Fin.tail]
      fun_prop
  -- the derivative of `F` along a line, and the lines of the coordinates
  have hline : ∀ z ∈ Icc a b, ∀ u : Fin n → ℂ,
      HasDerivAt (fun t : ℝ => F (Φ z + (t : ℂ) • u)) (fderiv ℂ F (Φ z) u) 0 := fun z hz u => by
    have h1 : HasDerivAt (fun t : ℂ => Φ z + t • u) u ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).smul_const u).const_add (Φ z)
    exact ((hF.differentiableAt (hU.mem_nhds (hin z hz))).hasFDerivAt.comp_hasDerivAt_of_eq _ h1
      (by simp)).comp_ofReal
  have htop : ∀ z ∈ Icc a b, fderiv ℝ (G 0) z (Pi.single 0 1) =
      Matrix.trace ((shiftMatrix A (z 0)).adjugate * (Complex.I • A.map Complex.ofReal)) *
        F (Φ z) +
        (shiftMatrix A (z 0)).det * fderiv ℂ F (Φ z) (w z) := fun z hz => by
    rw [← (hGd z hz 0).lineDeriv_eq_fderiv]
    have hdet : HasDerivAt (fun t : ℝ => (shiftMatrix A (z 0 + t)).det)
        (Matrix.trace ((shiftMatrix A (z 0)).adjugate * (Complex.I • A.map Complex.ofReal))) 0 := by
      refine HasDerivAt.comp_const_add (f := fun u => (shiftMatrix A u).det) (z 0) 0 ?_
      simpa using hasDerivAt_det_shiftMatrix A (z 0)
    have h1 := hdet.fun_mul (hline z hz (w z))
    refine HasLineDerivAt.lineDeriv (?_ : HasDerivAt _ _ _)
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h1
    refine h1.congr_of_eventuallyEq (.of_forall fun t => ?_)
    have ht : Fin.tail (z + t • Pi.single 0 1) = Fin.tail z := by
      funext i; simp [Fin.tail]
    simp only [G, Fin.cons_zero, Φ, y, ht, w]
    congr 2
    · simp
    · funext i
      simp
      ring
  have hsides : ∀ z ∈ Icc a b, ∀ j, fderiv ℝ (G j.succ) z (Pi.single j.succ 1) =
      -(((shiftMatrix A (z 0)).adjugate * (Complex.I • A.map Complex.ofReal)) j j * F (Φ z) +
        ((shiftMatrix A (z 0)).adjugate *ᵥ w z) j *
          fderiv ℂ F (Φ z) (col (z 0) j)) := fun z hz j => by
    rw [← (hGd z hz j.succ).lineDeriv_eq_fderiv]
    set adj := (shiftMatrix A (z 0)).adjugate
    set B := Complex.I • A.map Complex.ofReal
    have hlin : HasDerivAt (fun t : ℝ => (adj *ᵥ w z) j + (t : ℂ) * (adj * B) j j)
        ((adj * B) j j) 0 := by
      simpa using (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const ((adj * B) j j)).const_add
        ((adj *ᵥ w z) j)).comp_ofReal
    have h1 := (hlin.fun_mul (hline z hz (col (z 0) j))).fun_neg
    refine HasLineDerivAt.lineDeriv (?_ : HasDerivAt _ _ _)
    simp only [Complex.ofReal_zero, zero_smul, zero_mul, add_zero] at h1
    refine h1.congr_of_eventuallyEq (.of_forall fun t => ?_)
    have hy : ∀ i, shiftHeight v x₀ A (Fin.tail (z + t • Pi.single j.succ 1)) i =
        y z i + t * A i j := fun i => by
      have ht : Fin.tail (z + t • Pi.single j.succ 1) = Fin.tail z + t • Pi.single j 1 := by
        funext m
        rcases eq_or_ne m j with rfl | hm <;> simp [Fin.tail, *]
      rw [ht]
      simp [y, shiftHeight, add_sub_right_comm, mulVec_add, mulVec_smul, add_assoc]
    have hz0 : (z + t • Pi.single j.succ 1 : Fin (n + 1) → ℝ) 0 = z 0 := by
      simp [(Fin.succ_ne_zero j).symm]
    have hwj : (fun i => Complex.I *
        ((shiftHeight v x₀ A (Fin.tail (z + t • Pi.single j.succ 1)) i : ℝ) : ℂ)) =
        w z + (t : ℂ) • fun i => B i j := by
      funext i
      simp [hy, w, B]
      ring
    have hpt : complexPoint (Fin.tail (z + t • Pi.single j.succ 1))
        (z 0 • shiftHeight v x₀ A (Fin.tail (z + t • Pi.single j.succ 1))) =
        Φ z + (t : ℂ) • col (z 0) j := by
      funext i
      rcases eq_or_ne i j with rfl | hij
      · simp [hy, Φ, col, shiftMatrix, Fin.tail]
        ring
      · simp [hy, Φ, col, shiftMatrix, Fin.tail, hij]
        ring
    simp only [G, Fin.cons_succ, shiftFlux, hz0, hwj, hpt, mulVec_add, mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rfl
  -- the divergence vanishes
  have hdiv : ∀ z ∈ Icc a b, ∑ i, fderiv ℝ (G i) z (Pi.single i 1) = 0 := fun z hz => by
    rw [Fin.sum_univ_succ, htop z hz, Finset.sum_congr rfl fun j _ => hsides z hz j,
      Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    set adj := (shiftMatrix A (z 0)).adjugate
    have hc : ∑ j, ((adj *ᵥ w z) j) * fderiv ℂ F (Φ z) (col (z 0) j) =
        (shiftMatrix A (z 0)).det * fderiv ℂ F (Φ z) (w z) := by
      simp only [← smul_eq_mul, ← map_smul, ← map_sum]
      congr 1
      calc ∑ j, (adj *ᵥ w z) j • col (z 0) j = shiftMatrix A (z 0) *ᵥ (adj *ᵥ w z) := by
            funext i
            simp [mulVec, dotProduct, col, mul_comm]
        _ = _ := by rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    rw [hc]
    simp only [Matrix.trace, diag]
    ring
  have h := integral_divergence_of_hasFDerivAt_off_countable' (E := ℂ) a b
    (prismLower_le_prismUpper N k) G (fun i z => fderiv ℝ (G i) z) ∅ countable_empty
    (fun i z hz => (hGd z hz i).continuousAt.continuousWithinAt)
    (fun z hz i => (hGd z ⟨fun l => (hz.1 l trivial).1.le, fun l => (hz.1 l trivial).2.le⟩
      i).hasFDerivAt)
    (integrableOn_zero.congr_fun (fun z hz => (hdiv z hz).symm) measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc hdiv, integral_zero, Fin.sum_univ_succ] at h
  have hface : ∀ s : ℝ, (fun x : Fin n → ℝ => G 0 (Fin.insertNth 0 s x)) =
      fun x => (shiftMatrix A s).det * F (complexPoint x (s • shiftHeight v x₀ A x)) := fun s => by
    funext x
    simp [G, Φ, y, Fin.insertNth_zero']
  have hcell : Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0) = cell N k := by
    simp [a, b, prismLower, prismUpper, cell, Fin.succAbove_zero, Function.comp_def]
  have hhi : ∀ j : Fin n, ∫ x in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
      G j.succ (j.succ.insertNth (b j.succ) x) =
        -sideIntegral (shiftFlux F v x₀ A j) N j (k + Pi.single j 1) := fun j => by
    rw [sideIntegral, prismSide_add_single, ← integral_neg]
    simp [b, prismUpper, prismSide, a, G]
  have hlo : ∀ j : Fin n, ∫ x in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
      G j.succ (j.succ.insertNth (a j.succ) x) =
        -sideIntegral (shiftFlux F v x₀ A j) N j k := fun j => by
    rw [sideIntegral, ← integral_neg]
    simp [prismSide, a, b, prismLower, G]
  simp only [hface, hcell, hhi, hlo] at h
  simp only [a, b, prismLower, prismUpper, Fin.cons_zero, one_smul, zero_smul,
    integral_const_mul] at h
  rw [show shiftMatrix A 0 = 1 by simp [shiftMatrix], det_one, one_mul] at h
  rw [Finset.sum_congr rfl fun j _ => (neg_sub_neg _ _).trans (neg_sub _ _).symm,
    Finset.sum_neg_distrib] at h
  linear_combination -h

/-- The integral over a side on an outer facet is small. -/
theorem norm_sideIntegral_le {g : ℝ → (Fin n → ℝ) → ℂ} (hN : 0 < N) (j : Fin n) (k : Fin n → ℤ)
    {B : ℝ}
    (hB : ∀ x, x j = (k j : ℝ) / N →
      (∀ i, i ≠ j → x i ∈ Icc ((k i : ℝ) / N) (((k i : ℝ) + 1) / N)) →
      ∀ s ∈ Icc (0 : ℝ) 1, ‖g s x‖ ≤ B) :
    ‖sideIntegral g N j k‖ ≤ B * ((N : ℝ) / (N : ℝ) ^ n) := by
  rw [← volume_real_prismSide hN j k]
  refine norm_setIntegral_le_of_norm_le_const (isCompact_Icc.measure_lt_top) fun x hx => ?_
  set z : Fin (n + 1) → ℝ := j.succ.insertNth ((k j : ℝ) / N) x
  have hz : z ∈ Icc (prismLower N k) (prismUpper N k) := Fin.insertNth_mem_Icc.2
    ⟨by
      simp only [prismLower, prismUpper, Fin.cons_succ, mem_Icc, le_refl, true_and]
      gcongr
      linarith, hx⟩
  obtain ⟨h0, ht⟩ := mem_prism_iff.1 hz
  exact hB _ (by simp [z, Fin.tail]) (fun i _ => ⟨ht.1 i, ht.2 i⟩) _ h0

/-- The jumps of the side integrals across the cells leave only the outer facets of one axis. -/
theorem norm_sum_sideIntegral_sub_le {g : ℝ → (Fin n → ℝ) → ℂ} {B : ℝ} (hN : 0 < N)
    (S : Finset (Fin n → ℤ)) (j : Fin n)
    (hside : ∀ x, IsOuterFacet N S j x → ∀ s ∈ Icc (0 : ℝ) 1, ‖g s x‖ ≤ B) :
    ‖∑ k ∈ S, (sideIntegral g N j (k + Pi.single j 1) - sideIntegral g N j k)‖ ≤
      2 * (S.card * (B * ((N : ℝ) / (N : ℝ) ^ n))) := by
  classical
  set e : Fin n → ℤ := Pi.single j 1 with he
  set T := sideIntegral g N j
  have hej : e j = 1 := Pi.single_eq_same ..
  have hei : ∀ i, i ≠ j → e i = 0 := fun i hi => Pi.single_eq_of_ne hi _
  have hsplit : ∑ k ∈ S, (T (k + e) - T k) = (∑ k ∈ S.filter fun k => k + e ∉ S, T (k + e)) -
      ∑ k ∈ S.filter fun k => k - e ∉ S, T k := by
    have hbij : ∑ k ∈ S.filter (fun k => k + e ∈ S), T (k + e) =
        ∑ k ∈ S.filter (fun k => k - e ∈ S), T k :=
      Finset.sum_nbij' (· + e) (· - e) (fun k hk => by simpa [and_comm] using hk)
        (fun k hk => by simpa [and_comm] using hk) (fun k _ => add_sub_cancel_right k e)
        (fun k _ => sub_add_cancel k e) fun k _ => rfl
    rw [Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not S (fun k => k + e ∈ S) fun k => T (k + e),
      ← Finset.sum_filter_add_sum_filter_not S (fun k => k - e ∈ S) T, hbij]
    abel
  have hlo : ∀ k ∈ S, k - e ∉ S → ‖T k‖ ≤ B * (N / (N : ℝ) ^ n) := fun k hk hk' =>
    norm_sideIntegral_le hN j k fun x hxj hx s hs => hside x ⟨k, hk, ⟨fun i => by
      rcases eq_or_ne i j with rfl | hi
      · exact hxj.ge
      · exact (hx i hi).1, fun i => by
      rcases eq_or_ne i j with rfl | hi
      · exact hxj.trans_le (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (Nat.cast_nonneg N))
      · exact (hx i hi).2⟩, .inl ⟨hxj, hk'⟩⟩ s hs
  have hhi : ∀ k ∈ S, k + e ∉ S → ‖T (k + e)‖ ≤ B * (N / (N : ℝ) ^ n) := fun k hk hk' =>
    norm_sideIntegral_le hN j (k + e) fun x hxj hx s hs => by
      have hxj' : x j = ((k j : ℝ) + 1) / N := by simp [hxj, hej]
      have hx' : ∀ i, i ≠ j → x i ∈ Icc ((k i : ℝ) / N) (((k i : ℝ) + 1) / N) := fun i hi => by
        simpa [hei i hi] using hx i hi
      refine hside x ⟨k, hk, ⟨fun i => ?_, fun i => ?_⟩, .inr ⟨hxj', hk'⟩⟩ s hs
      · rcases eq_or_ne i j with rfl | hi
        · exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (Nat.cast_nonneg N)).trans_eq hxj'.symm
        · exact (hx' i hi).1
      · rcases eq_or_ne i j with rfl | hi
        · exact hxj'.le
        · exact (hx' i hi).2
  have hcount : ∀ (P : (Fin n → ℤ) → Prop) [DecidablePred P] (W : (Fin n → ℤ) → ℂ),
      (∀ k ∈ S, P k → ‖W k‖ ≤ B * (N / (N : ℝ) ^ n)) →
        ‖∑ k ∈ S.filter P, W k‖ ≤ S.card * (B * (N / (N : ℝ) ^ n)) := by
    intro P _ W hW
    refine (norm_sum_le_of_le _ fun k hk => hW k (Finset.mem_filter.1 hk).1
      (Finset.mem_filter.1 hk).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rcases (S.filter P).eq_empty_or_nonempty with h0 | ⟨k, hk⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]
      rcases le_or_gt 0 (B * (N / (N : ℝ) ^ n)) with hB | hB
      · positivity
      · -- a negative bound is met by no outer facet, so the set is empty
        rcases S.eq_empty_or_nonempty with rfl | hne
        · simp
        · obtain ⟨k, hk, hmax⟩ := S.exists_max_image (fun k => k j) hne
          have hk' : k + e ∉ S := fun h => by
            have := hmax _ h
            simp [hej] at this
          exact absurd ((norm_nonneg _).trans (hhi k hk hk')) (not_le.2 hB)
    · refine mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) ?_
      exact (norm_nonneg _).trans (hW k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2)
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add (hcount _ _ hhi) (hcount _ _ hlo)

/-- **Shift of the cells to the graph of `x ↦ v + A (x - x₀)`.** The integrals over the cells and
over their images differ at most by the bounds of `F` and of the cofactors on the outer facets. -/
theorem norm_integral_affineShift_sub_le {B : ℝ} {L : Fin n → ℝ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hN : 0 < N) (S : Finset (Fin n → ℤ)) (v x₀ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hmem : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ s ∈ Icc (0 : ℝ) 1,
      complexPoint x (s • (v + A *ᵥ (x - x₀))) ∈ U)
    (hside : ∀ j x, IsOuterFacet N S j x → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖F (complexPoint x (s • (v + A *ᵥ (x - x₀))))‖ ≤ B)
    (hL : ∀ j x, IsOuterFacet N S j x → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖((1 + ((s : ℂ) * Complex.I) • A.map Complex.ofReal).adjugate *ᵥ
        fun i => Complex.I * (v + A *ᵥ (x - x₀)) i) j‖ ≤ L j) :
    ‖(1 + Complex.I • A.map Complex.ofReal).det *
          (∑ k ∈ S, ∫ x in cell N k, F (complexPoint x (v + A *ᵥ (x - x₀)))) -
        ∑ k ∈ S, ∫ x in cell N k, F (complexPoint x 0)‖ ≤
      2 * (∑ j, L j) * S.card * (N / (N : ℝ) ^ n) * B := by
  rw [show 1 + Complex.I • A.map Complex.ofReal = shiftMatrix A 1 by simp [shiftMatrix],
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_of_eq_of_le (congrArg _ ((Finset.sum_congr rfl fun k hk =>
    integral_cell_affineShift_sub hU hF k (hmem k hk)).trans Finset.sum_comm)) ?_
  refine (norm_sum_le _ _).trans ?_
  rw [show 2 * (∑ j, L j) * (S.card : ℝ) * (N / (N : ℝ) ^ n) * B =
      ∑ j, 2 * (S.card * (L j * B * (N / (N : ℝ) ^ n))) by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring]
  refine Finset.sum_le_sum fun j _ => norm_sum_sideIntegral_sub_le hN S j fun x hx s hs => ?_
  rw [shiftFlux, norm_mul]
  exact mul_le_mul (hL j x hx s hs) (hside j x hx s hs) (norm_nonneg _)
    ((norm_nonneg _).trans (hL j x hx s hs))

end VolumeConjecture.Expansion

end
