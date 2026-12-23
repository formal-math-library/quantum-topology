import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.UnderPairing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.BandDeletion
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HomologySphereDet
import Canon.Other.Proofs.Lemmas.NumberTheory.TernaryGaussSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyDivisors
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# `τ_ζ` at a sixth root on diagrams with unimodular linking matrix

At `a = exp (-5πi/12)` the colour `Ω_6` puts on a component `x⁴ - x² + s √3 (x³ - x)` parallels,
`s = ±1`. When some component has oddly many parallels, some component passes under oddly many,
and deleting two of its parallels pairs the terms off. The others are Gauss sums at three of the
linking matrix, which cancel against those of the curls. A Galois conjugation gives the other
primitive 24th roots.

## Main results

* `Canon.bracketEval_eq_zero_of_isPrimitiveRoot`
* `Canon.LinkDiagram.bracketEval_kirbyJones_six`
* `Canon.LinkDiagram.wrtValue_six_eq_one`
* `Canon.ClosedOrientedManifold.isWRTInvariant_six_iff_eq_one`
-/

noncomputable section

open Finset Matrix QuadraticForm

namespace Canon

/-- A Laurent polynomial over `ℤ` that vanishes at one primitive root of unity of order `n`
vanishes at every one. -/
theorem bracketEval_eq_zero_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {a z : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) n) (hz : IsPrimitiveRoot (z : ℂ) n) {p : LaurentPolynomial ℤ}
    (hp : bracketEval a p = 0) : bracketEval z p = 0 := by
  obtain ⟨k, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have he : ∀ u : ℂˣ, Polynomial.aeval (u : ℂ) q = bracketEval u p * (u : ℂ) ^ (k : ℤ) :=
    fun u => by
      rw [← bracketEval_T, ← map_mul, ← hq, bracketEval, LaurentPolynomial.eval₂_toLaurent]
      rfl
  have hq0 : Polynomial.aeval (a : ℂ) q = 0 := by rw [he, hp, zero_mul]
  have hdvd : minpoly ℤ (z : ℂ) ∣ q := by
    rw [← Polynomial.cyclotomic_eq_minpoly hz hn, Polynomial.cyclotomic_eq_minpoly ha hn]
    exact minpoly.isIntegrallyClosed_dvd (ha.isIntegral hn) hq0
  have hz0 : Polynomial.aeval (z : ℂ) q = 0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
    hdvd (minpoly.aeval ℤ _)
  exact (mul_eq_zero.1 (he z ▸ hz0)).resolve_right (zpow_ne_zero _ z.ne_zero)

section SixthRoot

variable {a : ℂˣ} (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12))

include ha in
/-- `exp (-5πi/12)` is a primitive 24th root of unity. -/
theorem isPrimitiveRoot_of_eq_exp : IsPrimitiveRoot (a : ℂ) 24 := by
  have h := (Complex.isPrimitiveRoot_exp 24 (by norm_num)).pow_of_coprime 5 (by norm_num)
  rw [← Complex.exp_nat_mul] at h
  have e : (a : ℂ) = (Complex.exp ((5 : ℕ) * (2 * Real.pi * Complex.I / (24 : ℕ))))⁻¹ := by
    rw [ha, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [e]
  exact h.inv

include ha in
/-- The weights `[1], …, [5]` of `Ω_6` are `1, -√3, 2, -√3, 1`. -/
theorem bracketEval_bracketQInt_succ (c : Fin 5) :
    bracketEval a (bracketQInt ((c : ℕ) + 1)) =
      ![1, -(Real.sqrt 3 : ℂ), 2, -(Real.sqrt 3 : ℂ), 1] c := by
  have hc : bracketEval a circleValue = (Real.sqrt 3 : ℂ) :=
    bracketEval_circleValue_eq_sqrt_three ha
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hval : bracketEval a (unknotColourValue c) =
      (-1) ^ (c : ℕ) * ![1, -(Real.sqrt 3 : ℂ), 2, -(Real.sqrt 3 : ℂ), 1] c := by
    have h3 := Polynomial.Chebyshev.S_add_two ℂ (1 : ℤ)
    have h4 := Polynomial.Chebyshev.S_add_two ℂ (2 : ℤ)
    norm_num at h3 h4
    rw [bracketEval_unknotColourValue, ← bracketEval_circleValue, hc]
    fin_cases c <;> simp [h3, h4, Polynomial.Chebyshev.S_two] <;> grind
  rw [unknotColourValue_eq, map_mul, map_pow, map_neg, map_one] at hval
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hval

end SixthRoot

/-- The coefficient of `k + 1` parallels in the colour `Ω_6` on a component of self-writhe `f`
at `exp (-5πi/12)`. -/
def sixColourCoeff (f : ℤ) (k : Fin 4) : ℂ :=
  ![-((-1) ^ f * (Real.sqrt 3 : ℂ)), -1, (-1) ^ f * (Real.sqrt 3 : ℂ), 1] k

/-- Two parallels more or fewer change the sign of the coefficient. -/
theorem sixColourCoeff_add_two (f : ℤ) (k : Fin 4) :
    sixColourCoeff f (k + 2) = -sixColourCoeff f k := by
  fin_cases k <;> simp [sixColourCoeff]

namespace LinkDiagram

variable {D : LinkDiagram} {a : ℂˣ}

/-- At `exp (-5πi/12)` the colour `Ω_6` on every component is a combination of the brackets of the
cables with one to four parallels. -/
theorem bracketEval_kirbyJones_six_eq_sum
    (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12)) :
    bracketEval a (D.kirbyJones 6) = ∑ k : D.Component → Fin 4,
      (∏ i, sixColourCoeff (D.selfWrithe i) (k i)) *
        bracketEval a (D.cable fun i => (k i : ℕ) + 1).kauffmanBracket := by
  classical
  let t : D.Component → Fin 5 → ℕ → ℂ := fun i c j =>
    bracketEval a (bracketQInt ((c : ℕ) + 1)) *
      ((((c : ℕ) : ℤ) * (D.selfWrithe i + 1)).negOnePow : ℤ) *
      ((Polynomial.Chebyshev.S ℤ ((c : ℕ) : ℤ)).coeff j : ℂ)
  have hS : ∀ c j : Fin 5, (Polynomial.Chebyshev.S ℤ ((c : ℕ) : ℤ)).coeff j =
      ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![-1, 0, 1, 0, 0], ![0, -2, 0, 1, 0],
        ![1, 0, -3, 0, 1]] c j := by
    intro c j
    have h3 := Polynomial.Chebyshev.S_add_two ℤ (1 : ℤ)
    have h4 := Polynomial.Chebyshev.S_add_two ℤ (2 : ℤ)
    norm_num at h3 h4
    fin_cases j <;> fin_cases c <;>
      simp [h3, h4, Polynomial.Chebyshev.S_two, Polynomial.coeff_X, Polynomial.coeff_one,
        Polynomial.coeff_X_pow, mul_sub]
  have hS' : ∀ (c : Fin 5) (j : ℕ), 5 ≤ j →
      (Polynomial.Chebyshev.S ℤ ((c : ℕ) : ℤ)).coeff j = 0 := by
    intro c j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have h3 := Polynomial.Chebyshev.S_add_two ℤ (1 : ℤ)
    have h4 := Polynomial.Chebyshev.S_add_two ℤ (2 : ℤ)
    norm_num at h3 h4
    fin_cases c <;>
      simp [h3, h4, Polynomial.Chebyshev.S_two, Polynomial.coeff_X, Polynomial.coeff_one,
        Polynomial.coeff_X_pow, mul_sub]
  have hsum : ∀ i (j : Fin 5), ∑ c, t i c j =
      (vecCons 0 (sixColourCoeff (D.selfWrithe i))) j := by
    intro i j
    have hn : ∀ c : ℕ, (((((c : ℤ) * (D.selfWrithe i + 1)).negOnePow : ℤˣ) : ℤ) : ℂ) =
        (-((-1 : ℂ) ^ D.selfWrithe i)) ^ c := fun c => by
      rw [Int.cast_negOnePow, zpow_mul', zpow_add₀ (by norm_num), zpow_one, zpow_natCast,
        mul_neg_one]
    have hs : ((-1 : ℂ) ^ D.selfWrithe i) * (-1 : ℂ) ^ D.selfWrithe i = 1 := by
      rw [← zpow_add₀ (by norm_num)]
      exact (Even.add_self _).neg_one_zpow
    simp only [t, hS, hn, bracketEval_bracketQInt_succ ha, Fin.sum_univ_five]
    fin_cases j <;> simp [sixColourCoeff] <;> grind
  calc bracketEval a (D.kirbyJones 6)
      = ∑ c : D.Component → Fin 5, ∑ j ∈ Fintype.piFinset (fun _ : D.Component => range 5),
          (∏ i, t i (c i) (j i)) * bracketEval a (D.cable j).kauffmanBracket := by
        rw [kirbyJones, map_sum]
        refine sum_congr rfl fun c _ => ?_
        simp only [framedColoredJones, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
          coloredBracket, decoratedBracket, map_mul, map_sum, map_prod, mul_sum]
        refine Eq.trans (sum_congr rfl fun j _ => ?_)
          (sum_subset (f := fun j => (∏ i, t i (c i) (j i)) *
              bracketEval a (D.cable j).kauffmanBracket)
            (Fintype.piFinset_subset _ _ fun i j hj => ?_) fun j _ hj => ?_)
        · simp only [t, prod_mul_distrib, bracketEval, eq_intCast, map_intCast]
          push_cast
          ring
        · rw [mem_range]
          by_contra hge
          exact Polynomial.mem_support_iff.1 hj (hS' _ j (not_lt.1 hge))
        · obtain ⟨i, hi⟩ := not_forall.1 (fun h => hj (Fintype.mem_piFinset.2 h))
          rw [prod_eq_zero (f := fun i => t i (c i) (j i)) (mem_univ i)
            (by simp [t, Polynomial.notMem_support_iff.1 hi]), zero_mul]
    _ = ∑ j ∈ Fintype.piFinset (fun _ : D.Component => range 5),
          (∏ i, ∑ c, t i c (j i)) * bracketEval a (D.cable j).kauffmanBracket := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_mul, ← Fintype.prod_sum fun i c => t i c (j i)]
    _ = _ := by
        refine (sum_of_injOn (fun k i => (k i : ℕ) + 1) ?_ ?_ ?_ ?_).symm
        · intro k _ l _ h
          exact funext fun i => Fin.ext (Nat.succ_injective (congrFun h i))
        · intro k _
          simp only [Fintype.coe_piFinset, Set.mem_pi, coe_range, Set.mem_Iio]
          exact fun i _ => by omega
        · intro j hj hj'
          obtain ⟨i, hi⟩ : ∃ i, j i = 0 := by
            by_contra h
            push Not at h
            refine hj' ⟨fun i => ⟨j i - 1, ?_⟩, mem_univ _, funext fun i => ?_⟩
            · have := mem_range.1 (Fintype.mem_piFinset.1 hj i); omega
            · have := h i; simp; omega
          rw [prod_eq_zero (mem_univ i), zero_mul]
          simpa [hi] using hsum i 0
        · intro k _
          congr 1
          refine prod_congr rfl fun i _ => ?_
          simpa [Fin.val_succ] using (hsum i (k i).succ).symm

variable (D) in
/-- The Gauss sum at three of the passages under. -/
def underGaussSum : ℂ :=
  ∑ Y : D.Component → ZMod 3, ZMod.stdAddChar
    (∑ c, (D.sign c : ZMod 3) * Y (D.componentAt (c, false)) * Y (D.componentAt (c, true)))

/-- The terms with evenly many parallels on every component. -/
theorem sum_evenCopies_eq (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12))
    (hD : D.IsPlanar) :
    ∑ m : D.Component → Fin 2,
        (∏ i, sixColourCoeff (D.selfWrithe i) ((![1, 3] : Fin 2 → Fin 4) (m i))) *
          bracketEval a
            (D.cable fun i => ((![1, 3] : Fin 2 → Fin 4) (m i) : ℕ) + 1).kauffmanBracket =
      2 ^ Fintype.card D.Component * D.underGaussSum := by
  classical
  have hterm : ∀ m : D.Component → Fin 2,
      bracketEval a (D.cable fun i => ((![1, 3] : Fin 2 → Fin 4) (m i) : ℕ) + 1).kauffmanBracket =
        (∏ i, (3 : ℂ) ^ (m i : ℕ)) * D.underGaussSum := fun m => by
    have h2 : (fun i => ((![1, 3] : Fin 2 → Fin 4) (m i) : ℕ) + 1) =
        fun i => 2 * ((m i : ℕ) + 1) :=
      funext fun i => by generalize m i = b; fin_cases b <;> rfl
    rw [h2, bracketEval_cable_two_mul _ ha hD fun i => Nat.succ_pos _]
    refine (sum_blocks_eq (fun i => (m i : ℕ) + 1) (fun i => Nat.succ_pos _) fun Y =>
      ZMod.stdAddChar (∑ c, (D.sign c : ZMod 3) * Y (D.componentAt (c, false)) *
        Y (D.componentAt (c, true)))).trans ?_
    simp [underGaussSum]
  simp only [hterm, ← mul_assoc, ← prod_mul_distrib, ← sum_mul]
  rw [← Fintype.prod_sum fun i b => sixColourCoeff (D.selfWrithe i) (![1, 3] b) * (3 : ℂ) ^ (b : ℕ)]
  congr 1
  simp [sixColourCoeff, Fin.sum_univ_two]
  norm_num

/-- The terms with oddly many parallels on some component cancel. -/
theorem sum_oddCopies_eq_zero (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12))
    (hD : D.IsPlanar) (hU : IsUnit D.underMatrix.det) :
    ∑ k ∈ univ.filter (fun k : D.Component → Fin 4 => ∃ i, ((k i : ℕ) + 1 : ZMod 2) ≠ 0),
      (∏ i, sixColourCoeff (D.selfWrithe i) (k i)) *
        bracketEval a (D.cable fun i => (k i : ℕ) + 1).kauffmanBracket = 0 := by
  classical
  set U : Matrix D.Component D.Component (ZMod 2) := D.underMatrix.map (Int.cast : ℤ → ZMod 2)
  set par : (D.Component → Fin 4) → D.Component → ZMod 2 := fun k i => (k i : ℕ) + 1
  let f : (D.Component → Fin 4) → ℂ := fun k => (∏ i, sixColourCoeff (D.selfWrithe i) (k i)) *
    bracketEval a (D.cable fun i => (k i : ℕ) + 1).kauffmanBracket
  have hdet : IsUnit U.det := by
    rw [show U.det = (D.underMatrix.det : ZMod 2) from
      (RingHom.map_det (Int.castRingHom (ZMod 2)) D.underMatrix).symm]
    exact hU.map (Int.castRingHom (ZMod 2))
  have hex : ∀ t : D.Component → ZMod 2, (∃ i, t i ≠ 0) → ∃ i, (U *ᵥ t) i = 1 := by
    rintro t ⟨i, hi⟩
    by_contra h
    refine hi (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero (funext fun x => ?_)) i)
    exact ((show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide) _).resolve_right fun e => h ⟨x, e⟩
  have hrow : ∀ (k : D.Component → Fin 4) (i : D.Component), (U *ᵥ par k) i = 1 →
      Odd (∑ c, if D.componentAt (c, false) = i then (k (D.componentAt (c, true)) : ℕ) + 1
        else 0) := by
    intro k i hi
    rw [← ZMod.natCast_eq_one_iff_odd, ← hi]
    simp only [Matrix.mulVec, dotProduct, U, Matrix.map_apply, underMatrix, Int.cast_sum,
      sum_mul, Nat.cast_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    have hs : ((D.sign c : ℤ) : ZMod 2) = 1 := by unfold sign; split_ifs <;> simp
    by_cases h : D.componentAt (c, false) = i
    · rw [if_pos h, Fintype.sum_eq_single (D.componentAt (c, true))
        fun y hy => by rw [if_neg fun e => hy e.2.symm]; simp]
      simp [h, hs, par]
    · simp [h]
  have hflip : ∀ k i, (U *ᵥ par k) i = 1 → 2 ≤ (k i : ℕ) →
      f k + f (Function.update k i (k i + 2)) = 0 := by
    intro k i hi h2
    set k' := Function.update k i (k i + 2)
    have hj : bandLess (fun x => (k x : ℕ) + 1) i = fun x => (k' x : ℕ) + 1 := funext fun x => by
      by_cases h : x = i
      · subst h
        simp only [k', bandLess, Function.update_self, Fin.val_add]
        rw [show ((2 : Fin 4) : ℕ) = 2 from rfl]
        omega
      · simp [k', bandLess, Function.update_of_ne h]
    have hb := bracketEval_cable_bandLess ha hD (j := fun x => (k x : ℕ) + 1) (i := i)
      (fun x => Nat.succ_pos _) (by omega) (hrow k i hi)
    rw [hj] at hb
    simp only [f, k', hb]
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ
      (fun x => sixColourCoeff (D.selfWrithe x) (k' x)) (mem_univ i),
      prod_congr rfl fun x hx => show sixColourCoeff (D.selfWrithe x) (k' x) =
        sixColourCoeff (D.selfWrithe x) (k x) by
        rw [show k' x = k x from Function.update_of_ne (ne_of_mem_erase hx) _ _]]
    simp only [k', Function.update_self, sixColourCoeff_add_two]
    ring
  have hflip' : ∀ k i, par (Function.update k i (k i + 2)) = par k := fun k i => funext fun x => by
    by_cases h : x = i
    · subst h
      simp only [par, Function.update_self]
      revert x; intro x
      exact (show ∀ b : Fin 4, ((b + 2 : Fin 4) : ℕ) + 1 = ((b : ℕ) + 1 : ZMod 2) by decide) _
    · simp [par, Function.update_of_ne h]
  have htwo : ∀ b : Fin 4, b + 2 + 2 = b := by decide
  refine sum_involution (fun k hk => Function.update k (hex (par k) (mem_filter.1 hk).2).choose
      (k (hex (par k) (mem_filter.1 hk).2).choose + 2)) (fun k hk => ?_) (fun k hk _ h => ?_)
    (fun k hk => ?_) (fun k hk => ?_)
  · set i := (hex (par k) (mem_filter.1 hk).2).choose
    have hi1 := (hex (par k) (mem_filter.1 hk).2).choose_spec
    rcases le_or_gt 2 (k i : ℕ) with h2 | h2
    · exact hflip k i hi1 h2
    · have h := hflip (Function.update k i (k i + 2)) i (by rw [hflip']; exact hi1) (by
        rw [Function.update_self, Fin.val_add, show ((2 : Fin 4) : ℕ) = 2 from rfl]; omega)
      rw [Function.update_self, Function.update_idem, htwo, Function.update_eq_self] at h
      exact (add_comm _ _).trans h
  · have h' := congrFun h (hex (par k) (mem_filter.1 hk).2).choose
    rw [Function.update_self] at h'
    exact absurd h' ((show ∀ b : Fin 4, b + 2 ≠ b by decide) _)
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    show ∃ x, par _ x ≠ 0
    rw [hflip']
    exact (mem_filter.1 hk).2
  · set i := (hex (par k) (mem_filter.1 hk).2).choose
    have hcong : ∀ {t t' : D.Component → ZMod 2} (h : ∃ x, t x ≠ 0) (h' : ∃ x, t' x ≠ 0),
        t = t' → (hex t h).choose = (hex t' h').choose := by
      rintro t _ h h' rfl
      rfl
    have e : ∀ h, (hex (par (Function.update k i (k i + 2))) h).choose = i := fun h =>
      hcong h (mem_filter.1 hk).2 (hflip' k i)
    rw [e (by rw [hflip']; exact (mem_filter.1 hk).2), Function.update_self, Function.update_idem,
      htwo, Function.update_eq_self]

/-- For a unimodular linking matrix the Gauss sum at three is given by the inertia indices. -/
theorem underGaussSum_eq (hD : D.IsPlanar) (hU : IsUnit D.underMatrix.det) :
    D.underGaussSum =
      ternaryGaussSum ^ D.positiveIndex * (-ternaryGaussSum) ^ D.negativeIndex := by
  classical
  have hidx : D.positiveIndex = sigPos (IntegralForm.realForm D.underMatrix) ∧
      D.negativeIndex = sigNeg (IntegralForm.realForm D.underMatrix) :=
    IntegralForm.indices_eq_of_apply_eq two_pos (Equiv.refl _) 1 fun x y => by
      simp [doubledLinkingMatrix_eq_two_smul hD]
  rw [hidx.1, hidx.2, ← sum_stdAddChar_of_isUnimodular ⟨underMatrix_isSymm hD, hU⟩, underGaussSum]
  refine sum_congr rfl fun Y _ => congrArg _ ?_
  simp only [underMatrix, Int.cast_sum, sum_mul, mul_sum]
  symm
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_eq_single (D.componentAt (c, false)) fun x hx =>
      sum_eq_zero fun y _ => by simp [Ne.symm hx],
    Fintype.sum_eq_single (D.componentAt (c, true)) fun y hy => by simp [Ne.symm hy]]
  simp only [and_self, if_true]
  ring

/-- At `exp (-5πi/12)` the value of the colour `Ω_6` on a diagram with unimodular linking matrix
is a product of Gauss sums. -/
theorem bracketEval_kirbyJones_six (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12))
    (hD : D.IsPlanar) (hU : IsUnit D.underMatrix.det) :
    bracketEval a (D.kirbyJones 6) =
      (2 * ternaryGaussSum) ^ D.positiveIndex * (-(2 * ternaryGaussSum)) ^ D.negativeIndex := by
  classical
  have hcard : D.positiveIndex + D.negativeIndex = Fintype.card D.Component := by
    have h := IntegralForm.sign_det (underMatrix_isSymm hD) hU.ne_zero
    rw [← h.1]
    exact congrArg₂ (· + ·)
      (IntegralForm.indices_eq_of_apply_eq two_pos (Equiv.refl _) 1 fun x y => by
        simp [doubledLinkingMatrix_eq_two_smul hD]).1
      (IntegralForm.indices_eq_of_apply_eq two_pos (Equiv.refl _) 1 fun x y => by
        simp [doubledLinkingMatrix_eq_two_smul hD]).2
  rw [bracketEval_kirbyJones_six_eq_sum ha, ← sum_filter_add_sum_filter_not univ
    (fun k : D.Component → Fin 4 => ∃ i, ((k i : ℕ) + 1 : ZMod 2) ≠ 0),
    sum_oddCopies_eq_zero ha hD hU, zero_add]
  have heven := sum_evenCopies_eq ha hD
  rw [underGaussSum_eq hD hU] at heven
  rw [show -(2 * ternaryGaussSum) = 2 * -ternaryGaussSum by ring, mul_pow, mul_pow]
  refine Eq.trans ?_ (heven.trans (by rw [← hcard, pow_add]; ring))
  refine (sum_of_injOn (fun m i => (![1, 3] : Fin 2 → Fin 4) (m i)) ?_ ?_ ?_ ?_).symm
  · intro m _ m' _ h
    exact funext fun i =>
      (show Function.Injective (![1, 3] : Fin 2 → Fin 4) by decide) (congrFun h i)
  · intro m _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_exists, not_not]
    exact fun i => (show ∀ b : Fin 2, (((![1, 3] : Fin 2 → Fin 4) b : ℕ) + 1 : ZMod 2) = 0 by
      decide) (m i)
  · intro k hk hk'
    refine absurd ?_ hk'
    simp only [mem_filter, mem_univ, true_and, not_exists, not_not] at hk
    refine ⟨fun i => if k i = 1 then 0 else 1, mem_univ _, funext fun i => ?_⟩
    exact (show ∀ b : Fin 4, ((b : ℕ) + 1 : ZMod 2) = 0 →
      (![1, 3] : Fin 2 → Fin 4) (if b = 1 then 0 else 1) = b by decide) _ (hk i)
  · exact fun m _ => rfl

/-- `τ_ζ` at every primitive 24th root of a planar diagram with unimodular linking matrix
is `1`. -/
theorem wrtValue_six_eq_one (hD : D.IsPlanar) (hU : IsUnit D.underMatrix.det) {z : ℂˣ}
    (hz : IsPrimitiveRoot (z : ℂ) 24) : D.wrtValue 6 z = 1 := by
  classical
  let a : ℂˣ := Units.mk0 (Complex.exp (-(5 * Real.pi * Complex.I) / 12)) (Complex.exp_ne_zero _)
  have ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12) := rfl
  have hK' := KnotExample.curlMirror_isProjectionOf_curlKnot
  have hK := hK'.mirror
  rw [mirror_mirror] at hK
  have hu : ∀ (E : LinkDiagram) (e : ℤ), e = 1 ∨ e = -1 → E.IsPlanar →
      Subsingleton E.Component → (∀ x y, E.doubledLinkingMatrix x y = 2 * e) →
      IsUnit E.underMatrix.det := by
    intro E e he hE hs hd
    have hu1 : ∀ x y, E.underMatrix x y = e := fun x y => by
      have := hd x y
      rw [doubledLinkingMatrix_eq_two_smul hE, Matrix.smul_apply, smul_eq_mul] at this
      omega
    rw [show E.underMatrix = diagonal fun _ => e from Matrix.ext fun x y => by
      rw [hu1, Subsingleton.elim x y, diagonal_apply_eq], det_diagonal]
    exact IsUnit.prod_univ_iff.2 fun _ => by rcases he with rfl | rfl <;> simp
  have hcurl := bracketEval_kirbyJones_six ha hK.isPlanar
    (hu _ 1 (Or.inl rfl) hK.isPlanar curl_subsingleton doubledLinkingMatrix_curl)
  have hcurl' := bracketEval_kirbyJones_six ha hK'.isPlanar
    (hu _ (-1) (Or.inr rfl) hK'.isPlanar curl_mirror_subsingleton doubledLinkingMatrix_curl_mirror)
  rw [indices_curl.1, indices_curl.2, pow_one, pow_zero, mul_one] at hcurl
  rw [indices_curl_mirror.1, indices_curl_mirror.2, pow_zero, one_mul, pow_one] at hcurl'
  have hsix : bracketEval a (D.kirbyJones 6 - curl.kirbyJones 6 ^ D.positiveIndex *
      curl.mirror.kirbyJones 6 ^ D.negativeIndex) = 0 := by
    rw [map_sub, map_mul, map_pow, map_pow, hcurl, hcurl', bracketEval_kirbyJones_six ha hD hU,
      sub_self]
  have h := bracketEval_eq_zero_of_isPrimitiveRoot (by norm_num)
    (isPrimitiveRoot_of_eq_exp ha) hz hsix
  rw [map_sub, map_mul, map_pow, map_pow, sub_eq_zero] at h
  obtain ⟨h1, h2⟩ := bracketEval_kirbyJones_curl_ne_zero (r := 6) hz (by norm_num)
  rw [wrtValue, if_neg (by norm_num), h,
    div_self (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2))]

/-- A diagram of a framed link with unimodular linking matrix has unimodular linking matrix. -/
theorem RepresentsFramed.isUnit_det_underMatrix {F : SpatialFramedLink}
    (h : D.RepresentsFramed F) (hF : IsUnit F.linkingMatrix.det) :
    IsUnit D.underMatrix.det := by
  classical
  obtain ⟨κ, hκ⟩ := h.exists_componentEquiv
  obtain ⟨L, hL, -⟩ := h
  rwa [show D.underMatrix = F.linkingMatrix.submatrix κ κ from Matrix.ext fun x y => by
      have := hκ x y
      rw [doubledLinkingMatrix_eq_two_smul hL.isPlanar, Matrix.smul_apply, smul_eq_mul] at this
      simp only [submatrix_apply]
      omega, det_submatrix_equiv_self]

end LinkDiagram

namespace SpatialFramedLink

/-- At every primitive 24th root the only value `τ_ζ` of a framed link with unimodular linking
matrix is `1`. -/
theorem isWRTValue_six_iff_eq_one {L : SpatialFramedLink} (hL : IsUnit L.linkingMatrix.det)
    {z : ℂˣ} (hz : IsPrimitiveRoot (z : ℂ) 24) (x : ℂ) : L.IsWRTValue 6 z x ↔ x = 1 := by
  have h : ∀ D : LinkDiagram, D.RepresentsFramed L → D.wrtValue 6 z = 1 := fun D hD => by
    have hU := hD.isUnit_det_underMatrix hL
    obtain ⟨K, hK, -⟩ := hD
    exact LinkDiagram.wrtValue_six_eq_one hK.isPlanar hU hz
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact h D hD
  · rintro rfl
    obtain ⟨D, hD⟩ := L.exists_representsFramed
    exact ⟨D, hD, (h D hD).symm⟩

end SpatialFramedLink

namespace ClosedOrientedManifold

/-- `τ_ζ` at the order six of an integral homology sphere with a surgery presentation is `1`. -/
theorem isWRTInvariant_six_iff_eq_one {M : ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere M.carrier) (hex : ∃ L, M.IsPresentedBy L) {z : ℂˣ}
    (hz : IsPrimitiveRoot (z : ℂ) 24) (x : ℂ) : M.IsWRTInvariant 6 z x ↔ x = 1 := by
  constructor
  · rintro ⟨-, L, hL, hx⟩
    rw [if_neg (by norm_num)] at hx
    exact (SpatialFramedLink.isWRTValue_six_iff_eq_one (hL.isUnit_det hM) hz x).1 hx
  · rintro rfl
    obtain ⟨L, hL⟩ := hex
    exact ⟨⟨by norm_num, hz⟩, L, hL, by
      rw [if_neg (by norm_num)]
      exact (SpatialFramedLink.isWRTValue_six_iff_eq_one (hL.isUnit_det hM) hz 1).2 rfl⟩

end ClosedOrientedManifold

end Canon

end
