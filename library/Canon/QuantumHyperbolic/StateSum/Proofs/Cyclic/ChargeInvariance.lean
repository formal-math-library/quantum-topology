/-
The cyclic state sum does not depend on the charges.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.ChargeSpan
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.TypeCharge

/-!
# Independence of the charges

Changing the charges modulo `N` by an edge vector changes the weights of the tetrahedra by a gauge
transformation on the faces, hence the contraction by an `N`-th root of unity.  As the edge vectors
span the changes that keep the totals at the edges, all charges modulo `N` give one cyclic state
sum up to such a root.  The scalars of integral charges are collected on the edges by a separate
lemma, exactly for the roots made from numbers on the edges and otherwise up to a sign.

## Main results

* `SpineCalculus.TetComplex.cyclicContraction_edgeVector`: the gauge invariance.
* `SpineCalculus.TetComplex.exists_cyclicSum_eq_of_charge`: independence of the charges.
* `SpineCalculus.TetComplex.prod_chargeScalar_eq`, `phaseEq_prod_chargeScalar`:
  the scalars of integral charges.
-/

noncomputable section

open Finset SpineCalculus.Dilogarithm
open scoped Classical

namespace SpineCalculus.Dilogarithm

open QuantumHyperbolic

/-- The power `q 2 ^ p` through the scalar of integral charges of sum one. -/
theorem pow_eq_chargeScalar_mul {N : ℕ} {q : Fin 3 → ℂ} (h : ∀ i, q i ≠ 0) {c : Fin 3 → ℤ}
    (hc : c 0 + c 1 + c 2 = 1) :
    q 2 ^ (N / 2) = chargeScalar N q (c 0) (c 1) *
      ((-1) ^ (c 2 + 1) * ∏ i, q i ^ c i) ^ (N / 2) := by
  rw [chargeScalar, ← mul_pow, Fin.prod_univ_three]
  congr 1
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have e : c 2 + 1 = 2 + -c 0 + -c 1 := by linear_combination hc
  rw [e, show c 2 = 1 + -c 0 + -c 1 by linear_combination hc, neg_eq_neg_one_mul (q 1),
    neg_eq_neg_one_mul (q 2)]
  simp only [zpow_add₀ h2, zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num), mul_zpow, div_zpow, zpow_neg,
    zpow_one, even_two.neg_one_zpow]
  rcases Int.even_or_odd (c 0) with a | a <;> rcases Int.even_or_odd (c 1) with b | b <;>
    simp [a.neg_one_zpow, b.neg_one_zpow] <;> field_simp

end SpineCalculus.Dilogarithm

namespace SpineCalculus.TetComplex

variable {K : TetComplex} {ℓ : K.Tet → Equiv.Perm (Fin 4)} {N : ℕ} [NeZero N]

/-- A sum over states of products of kernels, at roots `q` and charges `c` on the three types. -/
def kernelSum (K : TetComplex) (ℓ : K.Tet → Equiv.Perm (Fin 4)) (N : ℕ) [NeZero N]
    (q : K.Tet → Fin 3 → ℂ) (c : K.Tet → Fin 3 → ZMod N) : ℂ :=
  ∑ σ : K.Face → ZMod N, ∏ t, chargeKernel N (Equiv.Perm.sign (ℓ t) = 1) (q t) (c t 0) (c t 1)
    (σ (K.listFace ℓ t 3)) (σ (K.listFace ℓ t 1)) (σ (K.listFace ℓ t 2)) (σ (K.listFace ℓ t 0))

/-- Changing the charges by an edge vector changes the contracted kernels by an `N`-th root of
unity. -/
theorem cyclicContraction_edgeVector (hN : Odd N) (hℓ : K.IsListing ℓ) (q : K.Tet → Fin 3 → ℂ)
    (c : K.Tet → Fin 3 → ZMod N) (l : K.Edge → ZMod N) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧
      kernelSum K ℓ N q (c + K.edgeVector ℓ N l) = ξ * kernelSum K ℓ N q c := by
  let fe : K.Tet → Fin 4 → Fin 3 → Fin 3 → ZMod N := fun t k m n => l (K.faceEdge ℓ t k m n)
  let sh : K.Tet → Fin 4 → ZMod N := fun t k => fe t k 0 2 - fe t k 1 2
  let ph : K.Tet → Fin 4 → ZMod N := fun t k =>
    K.listSign ℓ N t * (-1) ^ (k : ℕ) * (fe t k 0 1 - fe t k 1 2)
  have h : ∀ t, ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ σ : K.Face → ZMod N,
      chargeKernel N (Equiv.Perm.sign (ℓ t) = 1) (q t) ((c + K.edgeVector ℓ N l) t 0)
        ((c + K.edgeVector ℓ N l) t 1) (σ (K.listFace ℓ t 3)) (σ (K.listFace ℓ t 1))
        (σ (K.listFace ℓ t 2)) (σ (K.listFace ℓ t 0)) =
      ξ * ZMod.stdAddChar (∑ k, ph t k * σ (K.listFace ℓ t k)) *
        chargeKernel N (Equiv.Perm.sign (ℓ t) = 1) (q t) (c t 0) (c t 1)
          (σ (K.listFace ℓ t 3) + sh t 3) (σ (K.listFace ℓ t 1) + sh t 1)
          (σ (K.listFace ℓ t 2) + sh t 2) (σ (K.listFace ℓ t 0) + sh t 0) := by
    intro t
    obtain ⟨ξ, hξ, e⟩ := chargeKernel_gauge hN (Equiv.Perm.sign (ℓ t) = 1) (q t) (c t 0) (c t 1)
      ((c + K.edgeVector ℓ N l) t 0) ((c + K.edgeVector ℓ N l) t 1)
      (l (K.listEdge ℓ t 0 1)) (l (K.listEdge ℓ t 2 3))
      (l (K.listEdge ℓ t 0 3)) (l (K.listEdge ℓ t 1 2))
      (l (K.listEdge ℓ t 0 2)) (l (K.listEdge ℓ t 1 3))
      (by simp only [Pi.add_apply, edgeVector_zero, typeValue_two, typeValue_one, listSign]; ring)
      (by simp only [Pi.add_apply, edgeVector_one, typeValue_two, typeValue_zero, listSign])
    refine ⟨ξ, hξ, fun σ => ?_⟩
    rw [e]
    congr 1
    refine congrArg (fun z => ξ * ZMod.stdAddChar z) ?_
    simp only [Fin.sum_univ_four, ph, fe, faceEdge]
    simp [Fin.succAbove, Fin.lt_def, listSign]
    ring
  choose ξ hξ hker using h
  refine ⟨∏ t, ξ t, by rw [← prod_pow]; exact prod_eq_one fun t _ => hξ t, ?_⟩
  let S : K.Face → ZMod N := fun f => sh (K.side (f, false)).1 (K.sidePlace ℓ f false)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hS : ∀ t k, sh t k = S (K.listFace ℓ t k) := by
    intro t k
    obtain ⟨⟨f, b⟩, hfb⟩ := K.side.surjective (t, ℓ t k)
    have hk : K.sidePlace ℓ f b = k := by simp [sidePlace, hfb]
    have ht : (K.side (f, b)).1 = t := by rw [hfb]
    have hf : K.listFace ℓ t k = f := by simp [listFace, faceOf, ← hfb]
    rw [hf, ← hk, ← ht]
    cases b
    · rfl
    · simp only [S, sh, fe, faceEdge_true hℓ _ _ _ h02, faceEdge_true hℓ _ _ _ h12]
  have hph : ∀ σ : K.Face → ZMod N, ∑ t, ∑ k, ph t k * σ (K.listFace ℓ t k) = 0 := fun σ => by
    rw [sum_sidePlace (ℓ := ℓ)]
    refine sum_eq_zero fun f _ => ?_
    simp only [ph, fe, listFace_sidePlace, faceEdge_true hℓ _ _ _ h01,
      faceEdge_true hℓ _ _ _ h12, listSign_true hℓ]
    ring
  have hchi : ∀ v : K.Tet → ZMod N,
      ∏ t, (ZMod.stdAddChar (v t) : ℂ) = ZMod.stdAddChar (∑ t, v t) := fun v =>
    (map_prod (ZMod.stdAddChar : AddChar (ZMod N) ℂ).toMonoidHom
      (fun t => Multiplicative.ofAdd (v t)) univ).symm
  simp only [kernelSum, hker, prod_mul_distrib, hchi, hph, AddChar.map_zero_eq_one, mul_one,
    ← mul_sum, hS]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight S) fun σ => ∏ t : K.Tet,
    chargeKernel N (Equiv.Perm.sign (ℓ t) = 1) (q t) (c t 0) (c t 1) (σ (K.listFace ℓ t 3))
      (σ (K.listFace ℓ t 1)) (σ (K.listFace ℓ t 2)) (σ (K.listFace ℓ t 0))

/-- The cyclic contraction is the product of the powers `q 2 ^ p` times the contracted kernels. -/
theorem cyclicContraction_eq_kernelSum (q : K.Tet → Fin 3 → ℂ)
    (c : K.Tet → Fin 4 → Fin 4 → ZMod N) :
    K.cyclicContraction N ℓ q c =
      (∏ t, q t 2 ^ (N / 2)) * kernelSum K ℓ N q (K.typeCharge ℓ c) := by
  simp only [cyclicContraction, cyclicWeight, reducedEntry, kernelSum, prod_mul_distrib, mul_sum,
    typeCharge, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- All charges modulo an odd `N` give one cyclic state sum up to an `N`-th root of unity. -/
theorem exists_cyclicSum_eq_of_charge (hN : Odd N) (hℓ : K.IsListing ℓ)
    (hcs : K.HasConnectedStars) (hne : ∀ v : K.Vertex, ∃ t a, K.vertex t a = v)
    (hcard : Fintype.card K.Edge = Fintype.card K.Vertex + Fintype.card K.Tet) (r : K.Edge → ℂ)
    (q : K.Tet → Fin 3 → ℂ)
    {c c' : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c) (hc' : K.IsChargeMod N c') :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ K.cyclicSum N ℓ r q c' = ξ * K.cyclicSum N ℓ r q c := by
  obtain ⟨l, hl⟩ := exists_edgeVector_eq hN hℓ hcs hne hcard
    (K.typeCharge ℓ c' - K.typeCharge ℓ c)
    (fun t => by
      simp only [Pi.sub_apply]
      linear_combination hc'.sum_typeCharge (ℓ := ℓ) t - hc.sum_typeCharge (ℓ := ℓ) t)
    (fun l => by
      have h : K.edgePairing ℓ (K.typeCharge ℓ c') l = K.edgePairing ℓ (K.typeCharge ℓ c) l := by
        rw [edgePairing_eq_sum, edgePairing_eq_sum (c := K.typeCharge ℓ c)]
        refine sum_congr rfl fun e _ => ?_
        rw [edgePairing_single c' hc'.1 (fun t τ => (hc'.2.1 t τ).1),
          edgePairing_single c hc.1 (fun t τ => (hc.2.1 t τ).1), hc'.2.2, hc.2.2]
      simp only [edgePairing] at h ⊢
      simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, h, sub_self])
  obtain ⟨ξ, hξ, hk⟩ := cyclicContraction_edgeVector hN hℓ q
    (K.typeCharge ℓ c) l
  refine ⟨ξ, hξ, ?_⟩
  rw [hl, add_sub_cancel] at hk
  simp only [cyclicSum, cyclicContraction_eq_kernelSum, hk]
  ring

omit [NeZero N] in
/-- The scalars of integral charges, for the roots made from numbers on the edges, are the powers
`q 2 ^ p` over the powers of those numbers with the totals of the charges as exponents. -/
theorem prod_chargeScalar_eq (g : K.Edge → ℂ) (hg : ∀ e, g e ≠ 0) {q : K.Tet → Fin 3 → ℂ}
    (hq : ∀ t, q t = ![-(g (K.listEdge ℓ t 0 1) * g (K.listEdge ℓ t 2 3)),
      -(g (K.listEdge ℓ t 1 2) * g (K.listEdge ℓ t 0 3)),
      g (K.listEdge ℓ t 0 2) * g (K.listEdge ℓ t 1 3)])
    (c : K.Tet → Fin 3 → ℤ) (hc : ∀ t, c t 0 + c t 1 + c t 2 = 1) (m : K.Edge → ℤ)
    (hm : ∀ e, K.edgePairing ℓ c (fun x => if x = e then (1 : ℤ) else 0) = m e) :
    ∏ t, chargeScalar N (q t) (c t 0) (c t 1) =
      (∏ t, q t 2 ^ (N / 2)) * ((∏ e, g e ^ m e) ^ (N / 2))⁻¹ := by
  have hne : ∀ t i, q t i ≠ 0 := fun t i => by fin_cases i <;> simp [hq, hg]
  let U : K.Edge → Additive ℂˣ := fun e => Additive.ofMul (Units.mk0 (g e) (hg e))
  have hP : ∀ t, (-1) ^ (c t 2 + 1) * ∏ i, q t i ^ c t i =
      ((Additive.toMul (∑ i, c t i • K.typeValue ℓ U t i) : ℂˣ) : ℂ) := fun t => by
    have hodd : (-1 : ℂ) ^ (c t 2 + 1) * ((-1) ^ c t 0 * (-1) ^ c t 1) = 1 := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
        show c t 2 + 1 + (c t 0 + c t 1) = 2 by linear_combination hc t]
      norm_num
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, toMul_add, toMul_zsmul, typeValue,
      oppositePair, Matrix.cons_val, hq, U, toMul_ofMul, Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.val_mk0, mul_zpow]
    rw [← neg_one_mul (g (K.listEdge ℓ t 0 1) * _), ← neg_one_mul (g (K.listEdge ℓ t 1 2) * _)]
    simp only [mul_zpow]
    linear_combination (g (K.listEdge ℓ t 0 1) ^ c t 0 * g (K.listEdge ℓ t 2 3) ^ c t 0 *
      (g (K.listEdge ℓ t 1 2) ^ c t 1 * g (K.listEdge ℓ t 0 3) ^ c t 1) *
      (g (K.listEdge ℓ t 0 2) ^ c t 2 * g (K.listEdge ℓ t 1 3) ^ c t 2)) * hodd
  have hpair : ∏ e, g e ^ m e =
      ∏ t, ((-1 : ℂ) ^ (c t 2 + 1) * ∏ i, q t i ^ c t i) := by
    have h1 : ((Additive.toMul (K.edgePairing ℓ c U) : ℂˣ) : ℂ) =
        ∏ t, ((-1 : ℂ) ^ (c t 2 + 1) * ∏ i, q t i ^ c t i) := by
      simp only [hP, edgePairing]
      rw [toMul_sum, Units.coe_prod]
    rw [← h1, edgePairing_eq_sum, toMul_sum, Units.coe_prod]
    refine prod_congr rfl fun e _ => ?_
    rw [hm, toMul_zsmul]
    simp [U]
  rw [prod_congr rfl fun t _ => pow_eq_chargeScalar_mul (hne t) (hc t), prod_mul_distrib,
    prod_pow, hpair, mul_inv_cancel_right₀]
  exact pow_ne_zero _ (hpair ▸ prod_ne_zero_iff.2 fun e _ => zpow_ne_zero _ (hg e))

omit [NeZero N] in
/-- The scalars of integral charges are, up to a phase, the powers `q 2 ^ p` over the powers of
the roots on the edges with the totals of the charges as exponents. -/
theorem phaseEq_prod_chargeScalar (r : K.Edge → ℂ) (hr : ∀ e, r e ≠ 0)
    (q : K.Tet → Fin 3 → ℂ)
    (hq : ∀ t i, q t i ^ 2 =
      (r (K.oppositePair ℓ t i).1 * r (K.oppositePair ℓ t i).2) ^ 2)
    (c : K.Tet → Fin 3 → ℤ) (hc : ∀ t, c t 0 + c t 1 + c t 2 = 1) (m : K.Edge → ℤ)
    (hm : ∀ e, K.edgePairing ℓ c (fun x => if x = e then (1 : ℤ) else 0) = m e) :
    PhaseEq N (∏ t, chargeScalar N (q t) (c t 0) (c t 1))
      ((∏ t, q t 2 ^ (N / 2)) * ((∏ e, r e ^ m e) ^ (N / 2))⁻¹) := by
  let q' : K.Tet → Fin 3 → ℂ := fun t => ![-(r (K.listEdge ℓ t 0 1) * r (K.listEdge ℓ t 2 3)),
    -(r (K.listEdge ℓ t 1 2) * r (K.listEdge ℓ t 0 3)),
    r (K.listEdge ℓ t 0 2) * r (K.listEdge ℓ t 1 3)]
  have hsq : ∀ t i, q' t i ^ 2 = q t i ^ 2 := fun t i => by
    rw [hq]; fin_cases i <;> simp [q', oppositePair]
  have hq2 : ∀ t, q t 2 ≠ 0 := fun t h => by
    have := hsq t 2
    simp [q', h, hr] at this
  have hscalar : ∀ (x y : Fin 3 → ℂ) (a b : ℤ), (∀ i, x i ^ 2 = y i ^ 2) →
      chargeScalar N x a b ^ 2 = chargeScalar N y a b ^ 2 := fun x y a b h => by
    have hz : ∀ (z : ℂ) (k : ℤ), (z ^ k) ^ 2 = (z ^ 2) ^ k := fun z k => by
      rw [← zpow_natCast, ← zpow_natCast, zpow_comm]
    simp only [chargeScalar, ← pow_mul, mul_comm (N / 2) 2]
    simp only [pow_mul, mul_pow, hz, div_pow, neg_sq, h]
  have h := prod_chargeScalar_eq (N := N) r hr (q := q') (fun _ => rfl) c hc m hm
  refine phaseEq_of_pow_eq (mul_ne_zero (prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (hq2 t))
    (inv_ne_zero (pow_ne_zero _ (prod_ne_zero_iff.2 fun e _ => zpow_ne_zero _ (hr e))))) ?_
  have hsquare : (∏ t, chargeScalar N (q t) (c t 0) (c t 1)) ^ 2 =
      (∏ t, chargeScalar N (q' t) (c t 0) (c t 1)) ^ 2 := by
    rw [← prod_pow univ 2 fun t => chargeScalar N (q t) (c t 0) (c t 1),
      ← prod_pow univ 2 fun t => chargeScalar N (q' t) (c t 0) (c t 1)]
    exact prod_congr rfl fun t _ => (hscalar _ _ _ _ (hsq t)).symm
  rw [pow_mul, pow_mul, hsquare, h]
  congr 1
  rw [mul_pow, mul_pow, ← prod_pow univ 2 fun t => q' t 2 ^ (N / 2),
    ← prod_pow univ 2 fun t => q t 2 ^ (N / 2)]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm (N / 2), pow_mul, pow_mul, hsq]

end SpineCalculus.TetComplex
