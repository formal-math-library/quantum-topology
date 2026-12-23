/-
Tests for the operators and the connection form of the Knizhnik–Zamolodchikov equations.
-/
import Canon.Published2.KZ.Connection
import Canon.KZ.Equations
import Canon.Lemmas.KZ.Flat

/-!
# Tests for `Published2.KZ.pairOperator` and `Published2.KZ.connectionForm`

The operator `t_ab` is computed on pure tensors. For a symmetric tensor `t_ab = t_ba`, for a
tensor that is not symmetric the two are different, and for an invariant tensor the operators
satisfy the relations of infinitesimal braids. The tensor `∑ E_ij ⊗ E_ji` of `gl₂` exchanges two
factors `ℂ²`.

The connection form is computed for two points, on translations, on dilations and on the motion of
one point; with it the Knizhnik–Zamolodchikov equations read `dF = ω F`, and the form is flat.
-/

namespace Published2.KZ.ConnectionSanity

open scoped TensorProduct
open KnizhnikZamolodchikov (configurationSpace)

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-! ### The operators of two factors -/

/-- The operator is the one in the Knizhnik–Zamolodchikov equations of the library. -/
theorem pairOperator_eq_leg (t : 𝔤 ⊗[ℂ] 𝔤) {a b : Fin n} (hab : a ≠ b) :
    pairOperator V t a b hab = _root_.KZ.leg V t a b := rfl

/-- For `t = x ⊗ y` the operator `t_ab` lets `x` act on the factor `a` and `y` on the factor
`b`. -/
theorem pairOperator_tmul_tprod (x y : 𝔤) {a b : Fin n} (hab : a ≠ b) (v : Fin n → V) :
    pairOperator V (x ⊗ₜ[ℂ] y) a b hab (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ fun c =>
        if c = a then ⁅x, v c⁆ else if c = b then ⁅y, v c⁆ else v c := by
  refine (_root_.KZ.leg_tmul_apply_tprod V x y hab v).trans (congrArg _ (funext fun c => ?_))
  by_cases ha : c = a
  · subst ha
    simp
  by_cases hb : c = b
  · subst hb
    simp [ha]
  · simp [ha, hb]

/-- The operator is additive in the tensor. -/
theorem pairOperator_add (t u : 𝔤 ⊗[ℂ] 𝔤) {a b : Fin n} (hab : a ≠ b) :
    pairOperator V (t + u) a b hab = pairOperator V t a b hab + pairOperator V u a b hab :=
  _root_.KZ.leg_tensor_add t u a b

/-- For a symmetric tensor the operators `t_ab` and `t_ba` are equal. -/
theorem pairOperator_symm {t : 𝔤 ⊗[ℂ] 𝔤} (ht : TensorProduct.comm ℂ 𝔤 𝔤 t = t) {a b : Fin n}
    (hab : a ≠ b) : pairOperator V t a b hab = pairOperator V t b a hab.symm := by
  have h := _root_.KZ.leg_comm_tensor (V := V) t hab
  rw [ht] at h
  exact h

/-- The operators of disjoint pairs of factors commute. -/
theorem commute_pairOperator_pairOperator (t : 𝔤 ⊗[ℂ] 𝔤) {a b c d : Fin n} (hab : a ≠ b)
    (hcd : c ≠ d) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    Commute (pairOperator V t a b hab) (pairOperator V t c d hcd) :=
  _root_.KZ.commute_leg_leg t t hca hcb hda hdb

/-- For a symmetric invariant tensor `t_ab` commutes with `t_ac + t_bc`. -/
theorem commute_pairOperator_add {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Commute (pairOperator V t a b hab) (pairOperator V t a c hac + pairOperator V t b c hbc) :=
  _root_.KZ.commute_leg_add_leg ht t hab hac.symm hbc.symm

section Matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- On two factors `ℂ²` the operator of the tensor `∑ E_ij ⊗ E_ji` of `gl₂` exchanges the
factors. -/
theorem pairOperator_casimir (c d : Fin 2) :
    pairOperator (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ))
        (0 : Fin 2) 1 zero_ne_one (PiTensorProduct.tprod ℂ ![Pi.single c 1, Pi.single d 1]) =
      PiTensorProduct.tprod ℂ ![Pi.single d 1, Pi.single c 1] :=
  _root_.KZ.leg_casimir_zero_one_tprod c d

/-- For the tensor `E₀₀ ⊗ E₁₁` of `gl₂` the operator `t_01` on two factors `ℂ²` fixes
`e₀ ⊗ e₁`. -/
theorem pairOperator_single_tprod :
    pairOperator (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 1 (1 : ℂ)) (0 : Fin 2) 1 zero_ne_one
        (PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1]) =
      PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1] := by
  rw [pairOperator_tmul_tprod]
  congr 1
  funext c
  ext i
  fin_cases c <;> fin_cases i <;> simp [Matrix.lie_apply]

/-- For the tensor `E₀₀ ⊗ E₁₁` of `gl₂`, which is not symmetric, the operators `t_01` and `t_10`
on two factors `ℂ²` are different: the first fixes `e₀ ⊗ e₁` and the second kills it. -/
theorem pairOperator_ne_symm :
    pairOperator (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 1 (1 : ℂ)) (0 : Fin 2) 1 zero_ne_one ≠
      pairOperator (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 1 (1 : ℂ)) (1 : Fin 2) 0 one_ne_zero := by
  intro h
  have h1 := LinearMap.congr_fun h
    (PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), (Pi.single 1 1 : Fin 2 → ℂ)])
  rw [pairOperator_tmul_tprod, pairOperator_tmul_tprod] at h1
  let m : MultilinearMap ℂ (fun _ : Fin 2 => Fin 2 → ℂ) ℂ :=
    (MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap ![LinearMap.proj 0, LinearMap.proj 1]
  have h2 := congrArg (PiTensorProduct.lift m) h1
  simp [m, Fin.prod_univ_two, Matrix.lie_apply] at h2

end Matrix

/-! ### The connection form -/

/-- The value of the connection form on a velocity of the points. -/
theorem connectionForm_apply (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (z : configurationSpace n) (v : Fin n → ℂ) :
    connectionForm V ħ t z v =
      (ħ / (2 * Real.pi * Complex.I)) • ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        ((v p.1.1 - v p.1.2) / (z.1 p.1.1 - z.1 p.1.2)) • pairOperator V t p.1.1 p.1.2 p.2.ne := by
  rw [connectionForm, LinearMap.smul_apply, LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp [KnizhnikZamolodchikov.oneForm, div_eq_inv_mul]

/-- For two points the form is `(ħ/2πi) t_01 (dz_0 - dz_1) / (z_0 - z_1)`. -/
theorem connectionForm_two (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (z : configurationSpace 2) (v : Fin 2 → ℂ) :
    connectionForm V ħ t z v =
      (ħ * (v 0 - v 1) / (2 * Real.pi * Complex.I * (z.1 0 - z.1 1))) •
        pairOperator V t (0 : Fin 2) 1 zero_ne_one := by
  rw [connectionForm_apply]
  have : (Finset.univ : Finset {p : Fin 2 × Fin 2 // p.1 < p.2}) = {⟨(0, 1), by decide⟩} := by
    decide
  rw [this, Finset.sum_singleton, smul_smul, div_mul_div_comm]

/-- The form vanishes on the velocity of a translation of all the points. -/
theorem connectionForm_const (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (z : configurationSpace n) (c : ℂ) :
    connectionForm V ħ t z (fun _ => c) = 0 := by
  simp [connectionForm_apply]

/-- On the velocity of a dilation of all the points the form is `ħ/2πi` times the sum of the
operators. -/
theorem connectionForm_self (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (z : configurationSpace n) :
    connectionForm V ħ t z z.1 = (ħ / (2 * Real.pi * Complex.I)) •
      ∑ p : {p : Fin n × Fin n // p.1 < p.2}, pairOperator V t p.1.1 p.1.2 p.2.ne := by
  rw [connectionForm_apply]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [div_self (sub_ne_zero.2 (z.2 _ _ p.2.ne)), one_smul]

/-- A sum over the pairs in increasing order of terms that vanish unless `a` is in the pair. -/
private theorem sum_pairs {M : Type*} [AddCommMonoid M] (G : Fin n × Fin n → M) (a : Fin n)
    (h0 : ∀ p, p.1 ≠ a → p.2 ≠ a → G p = 0) :
    ∑ p : {p : Fin n × Fin n // p.1 < p.2}, G p.1 =
      ∑ b ∈ Finset.univ.erase a, G (min a b, max a b) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
    (fun p => by simp) G]
  refine (Finset.sum_of_injOn (fun b => (min a b, max a b)) ?_ ?_ ?_ fun b _ => rfl).symm
  · intro b hb c hc h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rcases le_total a b with hab | hab <;> rcases le_total a c with hac | hac <;>
      simp_all
  · intro b hb
    have hb' : b ≠ a := Finset.ne_of_mem_erase hb
    simpa using hb'
  · rintro ⟨i, j⟩ hp h
    have hij : i < j := by simpa using hp
    refine h0 _ (fun hi => h ⟨j, ?_⟩) fun hj => h ⟨i, ?_⟩
    · simp only at hi
      subst hi
      simp [hij.le, hij.ne']
    · simp only at hj
      subst hj
      simp [hij.le, hij.ne]

/-- For a symmetric tensor the form on the motion of the point `a` alone is the right side of the
Knizhnik–Zamolodchikov equation for `a`: `(ħ/2πi) ∑_{b ≠ a} t_ab / (z_a - z_b)`. -/
theorem connectionForm_single (ħ : ℂ) {t : 𝔤 ⊗[ℂ] 𝔤} (ht : TensorProduct.comm ℂ 𝔤 𝔤 t = t)
    (z : configurationSpace n) (a : Fin n) :
    connectionForm V ħ t z (Pi.single a 1) = (ħ / (2 * Real.pi * Complex.I)) •
      ∑ b ∈ Finset.univ.erase a, (z.1 a - z.1 b)⁻¹ • _root_.KZ.leg V t a b := by
  rw [connectionForm_apply]
  refine congrArg _ ((sum_pairs (fun p => (((Pi.single a 1 : Fin n → ℂ) p.1 -
    (Pi.single a 1 : Fin n → ℂ) p.2) / (z.1 p.1 - z.1 p.2)) • _root_.KZ.leg V t p.1 p.2) a
    fun p h1 h2 => by simp [h1, h2]).trans (Finset.sum_congr rfl fun b hb => ?_))
  have hb' : b ≠ a := Finset.ne_of_mem_erase hb
  rcases hb'.lt_or_gt with h | h
  · have hs : _root_.KZ.leg V t b a = _root_.KZ.leg V t a b := pairOperator_symm V ht hb'
    simp only [min_eq_right h.le, max_eq_left h.le, hs]
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hb', zero_sub, ← neg_sub (z.1 a), neg_div_neg_eq,
      one_div]
  · simp only [min_eq_left h.le, max_eq_right h.le]
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hb', sub_zero, one_div]

/-- The sum over all ordered pairs of a symmetric function that vanishes on the diagonal is twice
the sum over the pairs in increasing order. -/
private theorem sum_sum_eq_two_nsmul {M : Type*} [AddCommMonoid M] (G : Fin n → Fin n → M)
    (hs : ∀ a b, G a b = G b a) (h0 : ∀ a, G a a = 0) :
    ∑ a, ∑ b, G a b = 2 • ∑ p : {p : Fin n × Fin n // p.1 < p.2}, G p.1.1 p.1.2 := by
  have e : ∀ a b, G a b = (if a < b then G a b else 0) + if b < a then G b a else 0 := fun a b => by
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.not_gt]
    · subst h
      simp [h0]
    · simp [h, h.not_gt, hs b a]
  have e' : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, G p.1.1 p.1.2 =
      ∑ a, ∑ b, if a < b then G a b else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
      (fun p => by simp) fun p => G p.1 p.2, Finset.sum_filter, Fintype.sum_prod_type]
  rw [e', two_nsmul]
  conv_lhs => enter [2, a, 2, b]; rw [e]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- For a symmetric invariant tensor the form is `ħ` times the sum over all ordered pairs of the
operators with half of the coefficients. -/
theorem connectionForm_eq_smul (ħ : ℂ) {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    (z : configurationSpace n) (v : Fin n → ℂ) :
    connectionForm V ħ t z v = ħ • _root_.KZ.connectionForm V t z.1 v := by
  rw [connectionForm_apply, _root_.KZ.connectionForm, sum_sum_eq_two_nsmul]
  · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [_root_.KZ.offDiagLeg, if_neg p.2.ne, pairOperator_eq_leg, smul_smul, smul_smul,
      _root_.KZ.formCoeff]
    congr 1
    have h1 := sub_ne_zero.2 (z.2 _ _ p.2.ne)
    have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    push_cast
    ring
  · intro a b
    by_cases hab : a = b
    · rw [hab]
    · rw [_root_.KZ.formCoeff_swap, _root_.KZ.offDiagLeg, _root_.KZ.offDiagLeg, if_neg hab,
        if_neg (Ne.symm hab), _root_.KZ.leg_swap ht hab]
  · intro a
    rw [_root_.KZ.offDiagLeg, if_pos rfl, smul_zero]

/-- The connection is flat: for a symmetric invariant tensor two values of the form at one point
commute. -/
theorem commute_connectionForm (ħ : ℂ) {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    (z : configurationSpace n) (v w : Fin n → ℂ) :
    Commute (connectionForm V ħ t z v) (connectionForm V ħ t z w) := by
  rw [connectionForm_eq_smul V ħ ht, connectionForm_eq_smul V ħ ht]
  exact ((_root_.KZ.connectionForm_commute ht (fun i j h => not_not.1 fun hij => z.2 i j hij h)
    v w).smul_left ħ).smul_right ħ

/-- The Knizhnik–Zamolodchikov equations are the equation `dF = ω F` for the connection form `ω`:
the derivative in the direction of the coordinate `a` is the value of the form on this direction,
applied to `F`. -/
theorem isSolutionOn_iff (ħ : ℂ) {t : 𝔤 ⊗[ℂ] 𝔤} (ht : TensorProduct.comm ℂ 𝔤 𝔤 t = t)
    {U : Set (Fin n → ℂ)} (hU : U ⊆ configurationSpace n) (F : (Fin n → ℂ) → ⨂[ℂ]^n V) :
    _root_.KZ.IsSolutionOn V ħ t U F ↔ IsOpen U ∧
      ∀ φ : Module.Dual ℂ (⨂[ℂ]^n V), AnalyticOnNhd ℂ (fun z => φ (F z)) U ∧
        ∀ (z : Fin n → ℂ) (hz : z ∈ U) (a : Fin n),
          deriv (fun w => φ (F (Function.update z a w))) (z a) =
            φ (connectionForm V ħ t ⟨z, hU hz⟩ (Pi.single a 1) (F z)) := by
  have key : ∀ (z : Fin n → ℂ) (hz : z ∈ U) (a : Fin n),
      connectionForm V ħ t ⟨z, hU hz⟩ (Pi.single a 1) (F z) = (ħ / (2 * Real.pi * Complex.I)) •
        ∑ b ∈ Finset.univ.erase a, (z a - z b)⁻¹ • _root_.KZ.leg V t a b (F z) := by
    intro z hz a
    rw [connectionForm_single V ħ ht]
    simp [LinearMap.sum_apply]
  constructor
  · rintro ⟨hU', -, h⟩
    exact ⟨hU', fun φ => ⟨(h φ).1, fun z hz a => ((h φ).2 z hz a).trans (by rw [key z hz])⟩⟩
  · rintro ⟨hU', h⟩
    exact ⟨hU', fun z hz i j hij => not_not.1 fun hne => hU hz i j hne hij,
      fun φ => ⟨(h φ).1, fun z hz a => ((h φ).2 z hz a).trans (by rw [key z hz])⟩⟩

/-- Along a path of configurations the form on the velocity is `ħ` times the operator of the
equation for the horizontal sections. -/
theorem connectionForm_velocity (ħ : ℂ) {t : 𝔤 ⊗[ℂ] 𝔤}
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) (γ : ℝ → Fin n → ℂ) (s : ℝ)
    (hs : γ s ∈ configurationSpace n) :
    connectionForm V ħ t ⟨γ s, hs⟩ (fun a => deriv (γ · a) s) =
      ħ • _root_.KZ.pathOperator V t γ s := by
  rw [connectionForm_eq_smul V ħ ht, _root_.KZ.pathOperator_eq_connectionForm ht]

section Matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- For two points, `ħ = 2πi` and the tensor `∑ E_ij ⊗ E_ji` of `gl₂` acting on `ℂ² ⊗ ℂ²`, the
form on a dilation of the two points fixes `e₀ ⊗ e₀`. -/
theorem connectionForm_casimir (z : configurationSpace 2) :
    connectionForm (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) (2 * Real.pi * Complex.I)
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ))
        z z.1 (PiTensorProduct.tprod ℂ fun _ => Pi.single 0 1) =
      PiTensorProduct.tprod ℂ fun _ => Pi.single 0 1 := by
  rw [connectionForm_two, mul_div_mul_left _ _ Complex.two_pi_I_ne_zero,
    div_self (sub_ne_zero.2 (z.2 0 1 zero_ne_one)), one_smul]
  exact _root_.KZ.leg_casimir_tprod_const zero_ne_one 0

end Matrix

end Published2.KZ.ConnectionSanity
