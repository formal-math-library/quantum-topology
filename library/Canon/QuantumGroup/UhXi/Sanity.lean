/-
Tests for the homomorphism `ξ` of the h-adic quantum group of `𝔰𝔩₂`.
-/
import Canon.QuantumGroup.UhXi
import Canon.QuantumGroup.UhHopfLinkPairing.Sanity
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Sanity
import Canon.Lemmas.QuantumGroup.UhClaspSlice
import Canon.Lemmas.QuantumGroup.UhXiVector

namespace QuantumGroup

namespace UhB

open PowerSeries

variable (k : Type*) [Field k] [CharZero k] {R : Type*} [Ring R] [Algebra k⟦X⟧ R] {V : ℕ → R}
  (hV : QuantumSl2.IsRepresentationRing k⟦X⟧ V)

/-! ### The defining formula -/

/-- On the class of `V_n` the homomorphism `ξ` is the slice of the clasp element by the quantum
trace in `V_n`. -/
theorem xi_apply_V (n : ℕ) :
    (xi k hV (V n) : UhB k (CartanDatum.typeA 1) (halfParameter k)) =
      Hadic.completedTensorSliceLeft (stdQuantumTrace k n)
        (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) := by
  have h := (Module.Basis.mk hV.linearIndependent hV.span_range.ge).constr_basis k⟦X⟧
    (fun n => (⟨Hadic.completedTensorSliceLeft (stdQuantumTrace k n)
        (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩),
      sliceLeft_stdQuantumTrace_claspElement_mem_center k n⟩ :
      Subalgebra.center k⟦X⟧ (UhB k (CartanDatum.typeA 1) (halfParameter k)))) n
  rw [Module.Basis.mk_apply] at h
  exact congrArg Subtype.val h

/-- The formula of the source: `ξ(y) = (id ⊗̂ tr_q^y)(J)` for `y = ∑ a_n V_n`, the slice of the
clasp element `J` by the quantum trace `tr_q^y = ∑ a_n tr_q^{V_n}` in `y`. -/
theorem xi_linearCombination (a : ℕ →₀ k⟦X⟧) :
    (xi k hV (Finsupp.linearCombination k⟦X⟧ V a) :
        UhB k (CartanDatum.typeA 1) (halfParameter k)) =
      Hadic.completedTensorSliceLeft (quantumTraceIn k a)
        (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, ZeroMemClass.coe_zero, quantumTraceIn, map_zero,
      Hadic.completedTensorSliceLeft_zero, LinearMap.zero_apply]
  | add a b ha hb =>
    rw [map_add, map_add, Subalgebra.coe_add, ha, hb, quantumTraceIn, quantumTraceIn,
      quantumTraceIn, map_add, Hadic.completedTensorSliceLeft_add, LinearMap.add_apply]
  | single n c =>
    rw [Finsupp.linearCombination_single, map_smul, Subalgebra.coe_smul, xi_apply_V,
      quantumTraceIn_single, Hadic.completedTensorSliceLeft_smul, LinearMap.smul_apply]

/-- The clasp is symmetric: `ξ(V_n)` is also the slice `(tr_q^{V_n} ⊗̂ id)(J)` of the clasp
element on its first leg. -/
theorem xi_apply_V_eq_sliceRight (n : ℕ) :
    (xi k hV (V n) : UhB k (CartanDatum.typeA 1) (halfParameter k)) =
      Hadic.completedTensorSliceRight (stdQuantumTrace k n)
        (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) := by
  rw [xi_apply_V]
  exact (sliceRight_mulLeft_K_inv_claspElement k (constantCoeff_halfParameter_ne_zero k)
    (CartanDatum.isFiniteType_of_fin_one _)
    (Matrix.traceLinearMap (Fin (n + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ
      (stdRep k (CartanDatum.typeA 1) (halfParameter k) n
        (constantCoeff_halfParameter_ne_zero k)).toLinearMap)
    fun a c => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply,
        map_mul]
      exact Matrix.trace_mul_comm _ _).symm

/-! ### The centre and the topology -/

/-- The values of `ξ` commute with every element of `U_h(𝔰𝔩₂)`. -/
theorem xi_mul_comm (y : R) (x : UhB k (CartanDatum.typeA 1) (halfParameter k)) :
    (xi k hV y : UhB k (CartanDatum.typeA 1) (halfParameter k)) * x = x * xi k hV y :=
  (Subalgebra.mem_center_iff.1 (xi k hV y).2 x).symm

/-- `ξ` is continuous for the `h`-adic topologies: it sends the multiples of `h^N` to
multiples of `h^N`. -/
theorem xi_X_pow_smul (N : ℕ) (y : R) :
    xi k hV ((X : k⟦X⟧) ^ N • y) = (X : k⟦X⟧) ^ N • xi k hV y :=
  map_smul _ _ _

/-! ### The value on the vector representation -/

/-- `ξ(V_1)` is the quantum Casimir element `C = (v - v⁻¹)² F E + v K + v⁻¹ K⁻¹`. -/
theorem xi_V_one :
    (xi k hV (V 1) : UhB k (CartanDatum.typeA 1) (halfParameter k)) =
      (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 •
          (F k (CartanDatum.typeA 1) (halfParameter k) 0 *
            E k (CartanDatum.typeA 1) (halfParameter k) 0) +
        ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) •
          (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
            UhB k (CartanDatum.typeA 1) (halfParameter k)) +
        (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
              (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
            UhB k (CartanDatum.typeA 1) (halfParameter k)) := by
  rw [xi_apply_V]
  have hE : stdRep k (CartanDatum.typeA 1) (halfParameter k) 1
      (constantCoeff_halfParameter_ne_zero k)
      (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0] := by
    rw [stdRep_E]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [stdE_apply, qInt_one]
  have hF : stdRep k (CartanDatum.typeA 1) (halfParameter k) 1
      (constantCoeff_halfParameter_ne_zero k)
      (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0] := by
    rw [stdRep_F]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [stdF_apply, qInt_one]
  have hH : stdRep k (CartanDatum.typeA 1) (halfParameter k) 1
      (constantCoeff_halfParameter_ne_zero k)
      (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1] := by
    rw [stdRep_H, stdH]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp
    rw [map_ofNat]
    norm_num
  have hK : stdRep k (CartanDatum.typeA 1) (halfParameter k) 1
      (constantCoeff_halfParameter_ne_zero k)
      (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
        UhB k (CartanDatum.typeA 1) (halfParameter k)) =
      !![(((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧), 0;
        0, ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧)] := by
    rw [stdRep_K_inv_typeA_one]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp
  refine (completionLinearLift_trace_claspElement_vector k _ hE hF hH _ _ _ hK).trans ?_
  have hv : ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) *
      ((((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 *
        (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) =
      (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
        (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 := by
    rw [mul_comm, mul_assoc, Units.inv_mul, mul_one]
  rw [smul_add, smul_smul, hv]
  abel

/-! ### The modules `V_n` -/

/-- The module `V_n` of the quantum traces is the module of highest weight `n` and rank `n + 1`:
the vector `e_0` of its basis is killed by `E` and has weight `n`, and the divided powers
`F^(j) e_0` are the vectors `e_j` of the basis. -/
theorem stdRep_highest_weight (n j : ℕ) :
    (stdRep k (CartanDatum.typeA 1) (halfParameter k) n (constantCoeff_halfParameter_ne_zero k)
        (E k (CartanDatum.typeA 1) (halfParameter k) 0)).mulVec (stdVec k n 0) = 0 ∧
      (stdRep k (CartanDatum.typeA 1) (halfParameter k) n
          (constantCoeff_halfParameter_ne_zero k)
          (H k (CartanDatum.typeA 1) (halfParameter k) 0)).mulVec (stdVec k n 0) =
        (n : k⟦X⟧) • stdVec k n 0 ∧
      (stdRep k (CartanDatum.typeA 1) (halfParameter k) n
          (constantCoeff_halfParameter_ne_zero k)
          (dividedPowerB (q k (halfParameter k))
            (F k (CartanDatum.typeA 1) (halfParameter k) 0) j)).mulVec (stdVec k n 0) =
        stdVec k n j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← stdEnd_apply]
    exact stdEnd_E_stdVec_zero (CartanDatum.typeA 1) (constantCoeff_halfParameter_ne_zero k) 0
  · rw [← stdEnd_apply, stdEnd_H_stdVec]
    simp
  · rw [← stdEnd_apply]
    have h := stdEnd_dividedPower_F_stdVec_zero (n := n) (CartanDatum.typeA 1)
      (constantCoeff_halfParameter_ne_zero k) (0 : Fin 1) j
    rw [q_pow_d_typeA_one] at h
    exact h

/-- Schur's lemma for the values of `ξ`: the module `V_m` has no endomorphisms besides the
scalars, so that the central element `ξ(y)` acts on it by a scalar, for every `y`. -/
theorem stdRep_xi_eq_smul_one (m : ℕ) (y : R) :
    stdRep k (CartanDatum.typeA 1) (halfParameter k) m (constantCoeff_halfParameter_ne_zero k)
        (xi k hV y) =
      stdRep k (CartanDatum.typeA 1) (halfParameter k) m (constantCoeff_halfParameter_ne_zero k)
          (xi k hV y) 0 0 •
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k⟦X⟧) :=
  eq_smul_one_of_commute_stdRep k m _ (by rw [← map_mul, ← map_mul, xi_mul_comm])
    (by rw [← map_mul, ← map_mul, xi_mul_comm])

/-! ### The action on the modules `V_m` -/

/-- The element `ξ(V_n)` acts on `V_m` by the quantum integer `[n + 1]` at `v^(m + 1)`, the
scalar `(v^((m + 1)(n + 1)) - v^(-(m + 1)(n + 1))) / (v^(m + 1) - v^(-(m + 1)))`. -/
theorem stdRep_xi_V (m n : ℕ) :
    stdRep k (CartanDatum.typeA 1) (halfParameter k) m (constantCoeff_halfParameter_ne_zero k)
        (xi k hV (V n)) =
      qInt (q k (halfParameter k) ^ ((m : ℤ) + 1)) ((n + 1 : ℕ) : ℤ) •
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k⟦X⟧) := by
  rw [xi_apply_V]
  have h := stdRep_sliceLeft_trace_claspElement (CartanDatum.typeA 1)
    (constantCoeff_halfParameter_ne_zero k) (CartanDatum.isFiniteType_of_fin_one _) (0 : Fin 1)
    m n
  rw [q_pow_d_typeA_one] at h
  exact h

/-- The same scalar without a denominator: `[m + 1] ξ(V_n)` acts on `V_m` by
`[(m + 1)(n + 1)]`. -/
theorem qInt_smul_stdRep_xi_V (m n : ℕ) :
    qInt (q k (halfParameter k)) ((m : ℤ) + 1) •
        stdRep k (CartanDatum.typeA 1) (halfParameter k) m
          (constantCoeff_halfParameter_ne_zero k) (xi k hV (V n)) =
      qInt (q k (halfParameter k)) (((m + 1) * (n + 1) : ℕ) : ℤ) •
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k⟦X⟧) := by
  have hv := q_nsmul_sub_inv_ne_zero k (CartanDatum.typeA 1) (halfParameter k)
    (constantCoeff_halfParameter_ne_zero k) (0 : Fin 1)
  rw [q_nsmul_eq, q_pow_d_typeA_one] at hv
  have h := qInt_zpow_mul_qInt (q k (halfParameter k)) hv ((m : ℤ) + 1) ((n + 1 : ℕ) : ℤ)
  rw [stdRep_xi_V, smul_smul, mul_comm, h,
    show ((m : ℤ) + 1) * ((n + 1 : ℕ) : ℤ) = (((m + 1) * (n + 1) : ℕ) : ℤ) by push_cast; ring]

/-! ### Products -/

/-- `ξ(V_n)` is the Chebyshev polynomial `S_n` in the quantum Casimir element `ξ(V_1)`. -/
theorem xi_V_eq_aeval (n : ℕ) :
    xi k hV (V n) = Polynomial.aeval (xi k hV (V 1)) (Polynomial.Chebyshev.S k⟦X⟧ n) := by
  conv_lhs => rw [hV.V_eq_aeval n]
  exact (Polynomial.aeval_algHom_apply (xi k hV) (V 1) _).symm

/-- `ξ(V_2) = C² - 1` for the quantum Casimir element `C = ξ(V_1)`, as `V_1 V_1 = V_0 + V_2`. -/
theorem xi_V_two : xi k hV (V 2) = xi k hV (V 1) ^ 2 - 1 := by
  have h := congrArg (xi k hV) hV.V_one_mul_V_one
  rw [map_mul, map_add, hV.V_zero, map_one] at h
  rw [pow_two, h, add_sub_cancel_left]

/-! ### The Hopf link pairing -/

/-- The quantum trace in `V_m` of `ξ(V_n)` is the value `⟨V_m, V_n⟩ = [(m + 1)(n + 1)]` of the
Hopf link pairing. -/
theorem stdQuantumTrace_xi_V (m n : ℕ) :
    stdQuantumTrace k m (xi k hV (V n)) =
      qInt (q k (halfParameter k)) (((m + 1) * (n + 1) : ℕ) : ℤ) := by
  rw [xi_apply_V, Hadic.apply_completedTensorSliceLeft]
  have h := completedTensorForm_trace_claspElement (CartanDatum.typeA 1)
    (constantCoeff_halfParameter_ne_zero k) (CartanDatum.isFiniteType_of_fin_one _) (0 : Fin 1)
    m n
  rw [q_pow_d_typeA_one] at h
  exact h

/-- The Hopf link pairing is the quantum trace of `ξ`: `⟨x, y⟩ = tr_q^x(ξ(y))` for
`x = ∑ a_n V_n` and `y = ∑ b_n V_n`. -/
theorem quantumTraceIn_xi (a b : ℕ →₀ k⟦X⟧) :
    quantumTraceIn k a (xi k hV (Finsupp.linearCombination k⟦X⟧ V b)) =
      hopfLinkPairing k a b := by
  rw [xi_linearCombination, Hadic.apply_completedTensorSliceLeft]
  rfl

/-! ### Independence of the model of the representation ring -/

/-- The map `ξ` does not depend on the model of the representation ring: it is carried along
the isomorphism of two models that matches the classes `V n`. -/
theorem xi_algEquiv {R' : Type*} [Ring R'] [Algebra k⟦X⟧ R'] {V' : ℕ → R'}
    (hV' : QuantumSl2.IsRepresentationRing k⟦X⟧ V') (e : R ≃ₐ[k⟦X⟧] R')
    (he : ∀ n, e (V n) = V' n) (y : R) : xi k hV' (e y) = xi k hV y := by
  have key : (xi k hV').toLinearMap ∘ₗ e.toLinearMap = (xi k hV).toLinearMap :=
    hV.linearMap_ext fun n => Subtype.ext (by
      rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, he, xi_apply_V, xi_apply_V])
  exact LinearMap.congr_fun key y

/-! ### Examples -/

/-- Example: in the polynomial model of the representation ring, where `V_n` is the Chebyshev
polynomial `S_n` in the class `T` of the vector representation, `ξ(T)` acts on the vector
representation `V_1` by `v² + v⁻²`, the eigenvalue there of the quantum Casimir element. -/
theorem stdRep_xi_chebyshev_X :
    stdRep k (CartanDatum.typeA 1) (halfParameter k) 1 (constantCoeff_halfParameter_ne_zero k)
        (xi k (QuantumSl2.IsRepresentationRing.chebyshev k⟦X⟧) Polynomial.X) =
      (((q k (halfParameter k) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) +
          (((q k (halfParameter k) ^ (2 : ℤ))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
  have h := stdRep_xi_V k (QuantumSl2.IsRepresentationRing.chebyshev k⟦X⟧) 1 1
  simp only [Nat.cast_one, Polynomial.Chebyshev.S_one] at h
  rw [h, ← qInt_two]
  norm_num

/-- In the vector representation `V_1`, the element `ξ(V_0) + ξ(V_2) = ξ(V_1 V_1)` acts by the
square of `v² + v⁻²`. -/
theorem stdRep_xi_V_zero_add_xi_V_two :
    stdRep k (CartanDatum.typeA 1) (halfParameter k) 1 (constantCoeff_halfParameter_ne_zero k)
        ((xi k hV (V 0) : UhB k (CartanDatum.typeA 1) (halfParameter k)) + xi k hV (V 2)) =
      (qInt (q k (halfParameter k) ^ (2 : ℤ)) 2 * qInt (q k (halfParameter k) ^ (2 : ℤ)) 2) •
        (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
  rw [← Subalgebra.coe_add, ← map_add, ← hV.V_one_mul_V_one, map_mul, Subalgebra.coe_mul,
    map_mul, stdRep_xi_V, smul_mul_smul_comm, mul_one]
  norm_num

/-! ### A non-example -/

/-- The element `ξ(V_1)` is not a scalar: it acts on the trivial module `V_0` by `v + v⁻¹` and on
the vector representation `V_1` by `v² + v⁻²`. -/
theorem xi_V_one_ne_smul_one (c : k⟦X⟧) :
    (xi k hV (V 1) : UhB k (CartanDatum.typeA 1) (halfParameter k)) ≠ c • 1 := by
  intro h
  have h0 := congrArg (fun z => stdRep k (CartanDatum.typeA 1) (halfParameter k) 0
    (constantCoeff_halfParameter_ne_zero k) z 0 0) h
  have h1 := congrArg (fun z => stdRep k (CartanDatum.typeA 1) (halfParameter k) 1
    (constantCoeff_halfParameter_ne_zero k) z 0 0) h
  simp only [stdRep_xi_V, map_smul, map_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Nat.cast_zero, zero_add, zpow_one, Nat.cast_one] at h0 h1
  rw [show (((1 + 1 : ℕ) : ℕ) : ℤ) = 2 by norm_num, qInt_two] at h0 h1
  rw [show ((1 : ℤ) + 1) = 2 by norm_num] at h1
  have heq := h0.trans h1.symm
  rw [zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at heq
  have h1' : ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) *
      (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := Units.mul_inv _
  have hw : ∀ a : ℕ, a ≠ 0 → ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) ^ a ≠ 1 :=
    fun a ha => q_halfParameter_pow_ne_one k ha
  generalize ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) = w at heq h1' hw
  generalize (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = w' at heq h1'
  have key : (w ^ 3 - 1) * (w - 1) = 0 := by
    linear_combination (-w ^ 2) * heq + (w - w * w' - 1) * h1'
  rcases mul_eq_zero.1 key with h | h
  · exact hw 3 (by norm_num) (sub_eq_zero.1 h)
  · exact hw 1 one_ne_zero (by rw [pow_one]; exact sub_eq_zero.1 h)

/-- Non-example: the quantum dimension `V_n ↦ [n + 1]`, the slice of `1 ⊗̂ 1` by the quantum
traces, is another homomorphism from the representation ring to the centre; it is not `ξ`, as
its value at `V_1` is the scalar `[2] = v + v⁻¹`. -/
theorem xi_V_one_ne_qInt_two_smul_one :
    (xi k hV (V 1) : UhB k (CartanDatum.typeA 1) (halfParameter k)) ≠
      qInt (q k (halfParameter k)) 2 • 1 :=
  xi_V_one_ne_smul_one k hV _

/-! ### Injectivity -/

/-- The quantum Casimir element `ξ(V_1)` separates the modules `V_m`: the scalars
`v^(m + 1) + v^(-(m + 1))` by which it acts on them are pairwise distinct. -/
theorem qInt_two_q_zpow_injective :
    Function.Injective fun m : ℕ => qInt (q k (halfParameter k) ^ ((m : ℤ) + 1)) 2 := by
  have h1 : ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) *
      (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := Units.mul_inv _
  have hw : ∀ c : ℕ, c ≠ 0 → ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) ^ c ≠ 1 :=
    fun c hc => q_halfParameter_pow_ne_one k hc
  have hval : ∀ m : ℕ, qInt (q k (halfParameter k) ^ ((m : ℤ) + 1)) 2 =
      ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) ^ (m + 1) +
        (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) ^ (m + 1) := fun m => by
    rw [qInt_two, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  generalize ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) = w at h1 hw hval
  generalize (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = w' at h1 hval
  have aux : ∀ a d : ℕ, w ^ (a + 1) + w' ^ (a + 1) ≠
      w ^ (a + d + 1 + 1) + w' ^ (a + d + 1 + 1) := by
    intro a d h
    have e1 : w ^ (a + 1) * w' ^ (a + 1) = 1 := by rw [← mul_pow, h1, one_pow]
    have e2 : w ^ (d + 1) * w' ^ (d + 1) = 1 := by rw [← mul_pow, h1, one_pow]
    have hs : w ^ (a + d + 1 + 1) = w ^ (a + 1) * w ^ (d + 1) := by ring
    have hs' : w' ^ (a + d + 1 + 1) = w' ^ (a + 1) * w' ^ (d + 1) := by ring
    have hp : w ^ (2 * a + d + 3) = w ^ (a + 1) * w ^ (a + 1) * w ^ (d + 1) := by ring
    rw [hs, hs'] at h
    have key : (w ^ (d + 1) - 1) * (1 - w ^ (2 * a + d + 3)) = 0 := by
      rw [hp]
      linear_combination (w ^ (a + 1) * w ^ (d + 1)) * h - w ^ (d + 1) * e1 +
        (w ^ (d + 1) * w' ^ (d + 1)) * e1 + e2
    rcases mul_eq_zero.1 key with h2 | h2
    · exact hw (d + 1) (Nat.succ_ne_zero d) (sub_eq_zero.1 h2)
    · exact hw (2 * a + d + 3) (by omega) (sub_eq_zero.1 h2).symm
  intro a b hab
  simp only [hval] at hab
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact absurd hab (aux a d)
  · exact h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact absurd hab.symm (aux b d)

/-- `ξ` is injective: an element of the representation ring is a polynomial in the class `V_1`
of the vector representation, `ξ` sends it to the same polynomial in the quantum Casimir
element, and this acts on `V_m` by its value at `v^(m + 1) + v^(-(m + 1))`; a polynomial with
these infinitely many roots is zero. -/
theorem xi_injective : Function.Injective (xi k hV) := by
  obtain ⟨e, he, -⟩ := QuantumSl2.IsRepresentationRing.existsUnique_algEquiv hV
    (QuantumSl2.IsRepresentationRing.chebyshev k⟦X⟧)
  refine (injective_iff_map_eq_zero (xi k hV)).2 fun y hy => ?_
  have hX : e.symm Polynomial.X = V 1 := by
    rw [AlgEquiv.symm_apply_eq, he]
    simp
  have hroot : ∀ m : ℕ, (e y).IsRoot (qInt (q k (halfParameter k) ^ ((m : ℤ) + 1)) 2) := by
    intro m
    have hcomp : ((stdRep k (CartanDatum.typeA 1) (halfParameter k) m
          (constantCoeff_halfParameter_ne_zero k)).comp
          ((Subalgebra.center k⟦X⟧ (UhB k (CartanDatum.typeA 1) (halfParameter k))).val.comp
            (xi k hV))).comp (e.symm : Polynomial k⟦X⟧ →ₐ[k⟦X⟧] R) =
        Polynomial.aeval (algebraMap k⟦X⟧ (Matrix (Fin (m + 1)) (Fin (m + 1)) k⟦X⟧)
          (qInt (q k (halfParameter k) ^ ((m : ℤ) + 1)) 2)) := by
      refine Polynomial.algHom_ext ?_
      rw [Polynomial.aeval_X, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
      have h := stdRep_xi_V k hV m 1
      rw [Algebra.algebraMap_eq_smul_one]
      refine Eq.trans ?_ (h.trans ?_)
      · rw [AlgEquiv.coe_toAlgHom, hX]
        rfl
      · norm_num
    have h2 := AlgHom.congr_fun hcomp (e y)
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, AlgHom.comp_apply,
      AlgHom.comp_apply, hy, map_zero, map_zero, Polynomial.aeval_algebraMap_apply] at h2
    have h3 := congrFun (congrFun h2 0) 0
    rw [Matrix.zero_apply, Matrix.algebraMap_matrix_apply, if_pos rfl] at h3
    exact h3.symm
  have hzero : e y = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    (Set.infinite_of_injective_forall_mem (qInt_two_q_zpow_injective k) hroot)
  exact e.map_eq_zero_iff.1 hzero

/-! ### The source's ground field -/

/-- Over `ℚ`, the source's ground field, the values of `ξ` are elements of the quantized
enveloping algebra `UhSlTwo` of `𝔰𝔩₂` over `ℚ⟦X⟧`: the quantum trace in `V_2` of `ξ(V_3)` is the
quantum integer `[12]` at the unit `v` of `UhSlTwo`. -/
theorem stdQuantumTrace_xi_rat {R : Type*} [Ring R] [Algebra ℚ⟦X⟧ R] {V : ℕ → R}
    (hV : QuantumSl2.IsRepresentationRing ℚ⟦X⟧ V) :
    stdQuantumTrace ℚ 2 ((xi ℚ hV (V 3)).1 : UhSlTwo) = qInt UhSlTwo.v 12 :=
  stdQuantumTrace_xi_V ℚ hV 2 3

end UhB

end QuantumGroup
