import Canon.AlgebraicGeometry.DModule.DirectImageAffine
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section

open Polynomial MulOpposite

universe u

namespace RT.Witnesses.AlgebraicGeometry.DModule.DirectImageAffine

/-- Functions with the action of vector fields are a flat connection. -/
instance isFlatConnection_self {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] :
    ClassicalLanglands.IsFlatConnection A (Derivation k A A) A := by
  have h1 : ∀ (a : A) (D : Derivation k A A) (b : A), ⁅a • D, b⁆ = a • ⁅D, b⁆ :=
    fun _ _ _ => rfl
  have h2 : ∀ (D : Derivation k A A) (a b : A), ⁅D, a • b⁆ = a • ⁅D, b⁆ + ⁅D, a⁆ • b := by
    intro D a b
    change D (a * b) = a * D b + D a * b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
  constructor <;> intros <;> first
    | exact h1 _ _ _
    | exact h2 _ _ _
    | exact (h2 _ _ _).trans (add_comm _ _)


/-- `(L_θ ω)(v) = θ(ω(v)) - Σ ω(…, [θ, vᵢ], …)`. -/
theorem lieDeriv_apply {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (n : ℕ)
    (θ : Derivation k A A) (ω : AlternatingMap A (Derivation k A A) A (Fin n))
    (v : Fin n → Derivation k A A) :
    ClassicalLanglands.DeRhamForm.lieDeriv n θ ω v =
      θ (ω v) - ∑ i, ω (Function.update v i ⁅θ, v i⁆) := by
  first
    | exact (ClassicalLanglands.DeRhamForm.lieDerivData (A := A) (L := Derivation k A A)
        (N := A) n).2 θ ω v
    | exact (ClassicalLanglands.DeRhamForm.lieDerivData (A := A) (L := Derivation k A A)
        (N := A) n).2.1 θ ω v
    | exact (ClassicalLanglands.DeRhamForm.lieDerivData (A := A) (L := Derivation k A A)
        (N := A) n).3 θ ω v
    | exact (ClassicalLanglands.DeRhamForm.lieDerivData (A := A) (L := Derivation k A A)
        (N := A) n).4 θ ω v
    | exact rfl
    | (induction n with
        | zero =>
          rw [Fin.sum_univ_zero, sub_zero]
          refine Eq.trans
            (rfl : ClassicalLanglands.DeRhamForm.lieDeriv 0 θ ω v = θ (ω _)) ?_
          exact congrArg (fun u => θ (ω u)) (Subsingleton.elim _ _)
        | succ n ih =>
          have hstep : ClassicalLanglands.DeRhamForm.lieDeriv (n + 1) θ ω v =
              ClassicalLanglands.DeRhamForm.lieDeriv n θ (ω.curryLeft (v 0)) (Fin.tail v) -
                ω (Fin.cons ⁅θ, v 0⁆ (Fin.tail v)) := rfl
          have e1 : ω.curryLeft (v 0) (Fin.tail v) = ω v := by
            change ω (Fin.cons (v 0) (Fin.tail v)) = ω v
            rw [Fin.cons_self_tail]
          have e2 : ∑ i, ω.curryLeft (v 0) (Function.update (Fin.tail v) i ⁅θ, Fin.tail v i⁆) =
              ∑ i : Fin n, ω (Function.update v i.succ ⁅θ, v i.succ⁆) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            change ω (Fin.cons (v 0) (Function.update (Fin.tail v) i ⁅θ, v i.succ⁆)) = _
            rw [Fin.cons_update, Fin.cons_self_tail]
          have e3 : ω (Fin.cons ⁅θ, v 0⁆ (Fin.tail v)) = ω (Function.update v 0 ⁅θ, v 0⁆) := by
            refine congrArg (fun u => ω u) (funext fun j => ?_)
            refine Fin.cases ?_ (fun j => ?_) j
            · rw [Function.update_self]
              rfl
            · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
              rfl
          rw [hstep, ih, e1, e2, e3, Fin.sum_univ_succ]
          ring)
    | have h := ClassicalLanglands.DeRhamForm.lieDerivData (A := A) (L := Derivation k A A)
        (N := A) n
      try cases h
      cases n <;> try unfold ClassicalLanglands.DeRhamForm.lieDeriv
      all_goals try unfold ClassicalLanglands.DeRhamForm.lieDerivData

section Affine1

variable (k : Type u) [Field k] [CharZero k]

/-- `∂ = d/dx` on `k[x]`. -/
abbrev dEnd : Module.End k k[X] := (derivative : k[X] →ₗ[k] k[X])

/-- Multiplication by `a` on `k[x]`. -/
abbrev mEnd (a : k[X]) : Module.End k k[X] := LinearMap.mulLeft k a

/-- `c ↦ Σ cᵢ ∂ⁱ`. -/
def opOf : (ℕ →₀ k[X]) →ₗ[k] Module.End k k[X] :=
  Finsupp.lsum k fun i => LinearMap.mulRight k (dEnd k ^ i) ∘ₗ (Algebra.lmul k k[X]).toLinearMap

/-- `c ↦ Σ (-∂)ⁱ cᵢ`. -/
def adjOf : (ℕ →₀ k[X]) →ₗ[k] Module.End k k[X] :=
  Finsupp.lsum k fun i => LinearMap.mulLeft k ((-dEnd k) ^ i) ∘ₗ (Algebra.lmul k k[X]).toLinearMap

omit [CharZero k] in
theorem opOf_single (i : ℕ) (a : k[X]) : opOf k (Finsupp.single i a) = mEnd k a * dEnd k ^ i := by
  simp [opOf]; rfl

omit [CharZero k] in
theorem adjOf_single (i : ℕ) (a : k[X]) :
    adjOf k (Finsupp.single i a) = (-dEnd k) ^ i * mEnd k a := by
  simp [adjOf]; rfl

omit [CharZero k] in
theorem mEnd_mem (a : k[X]) : mEnd k a ∈ Algebra.diffOp k k[X] :=
  Submodule.mem_iSup_of_mem 1 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp [Algebra.diffOpCommutator]; ring

omit [CharZero k] in
theorem dEnd_mem : dEnd k ∈ Algebra.diffOp k k[X] :=
  Submodule.mem_iSup_of_mem 2 <| (Algebra.mem_diffOpOrderLT_succ _ 1 _).2 fun b =>
    (Algebra.mem_diffOpOrderLT_succ _ 0 _).2 fun c => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x => ?_
      simp [Algebra.diffOpCommutator, derivative_mul]; ring

omit [CharZero k] in
theorem opOf_mem (c : ℕ →₀ k[X]) : opOf k c ∈ Algebra.diffOp k k[X] := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add c d hc hd => rw [map_add]; exact add_mem hc hd
  | single i a => rw [opOf_single]; exact mul_mem (mEnd_mem k a) (pow_mem (dEnd_mem k) i)

omit [CharZero k] in
theorem adjOf_mem (c : ℕ →₀ k[X]) : adjOf k c ∈ Algebra.diffOp k k[X] := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add c d hc hd => rw [map_add]; exact add_mem hc hd
  | single i a =>
    rw [adjOf_single]; exact mul_mem (pow_mem (neg_mem (dEnd_mem k)) i) (mEnd_mem k a)

omit [CharZero k] in
/-- `[a ∂^{i+1}, x] = (i + 1) a ∂ⁱ`. -/
theorem commutator_X_single (i : ℕ) (a : k[X]) :
    Algebra.diffOpCommutator (AlgHom.id k k[X]) (opOf k (Finsupp.single (i + 1) a)) X =
      opOf k (Finsupp.single i (((i : k) + 1) • a)) := by
  refine LinearMap.ext fun p => ?_
  simp only [opOf_single, Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.comp_apply,
    Module.End.mul_apply, LinearMap.mulLeft_apply, Module.End.pow_apply, AlgHom.coe_id, id_eq]
  rw [mul_comm X p, iterate_derivative_mul_X, Nat.add_sub_cancel, nsmul_eq_mul,
    smul_eq_C_mul]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  ring

theorem exists_commutator_eq (b : ℕ →₀ k[X]) :
    ∃ c, Algebra.diffOpCommutator (AlgHom.id k k[X]) (opOf k c) X = opOf k b := by
  induction b using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [Algebra.diffOpCommutator]⟩
  | add b₁ b₂ h₁ h₂ =>
    obtain ⟨c₁, hc₁⟩ := h₁
    obtain ⟨c₂, hc₂⟩ := h₂
    refine ⟨c₁ + c₂, ?_⟩
    rw [map_add, map_add, ← hc₁, ← hc₂]
    simp only [Algebra.diffOpCommutator, LinearMap.add_comp, LinearMap.comp_add]
    abel
  | single i a =>
    refine ⟨Finsupp.single (i + 1) (((i : k) + 1)⁻¹ • a), ?_⟩
    rw [commutator_X_single, smul_smul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero i), one_smul]

omit [CharZero k] in
/-- An operator commuting with `x` is multiplication by its value at `1`. -/
theorem eq_mEnd_of_commutator (Q : Module.End k k[X])
    (h : Algebra.diffOpCommutator (AlgHom.id k k[X]) Q X = 0) : Q = mEnd k (Q 1) := by
  have hX (p : k[X]) : Q (X * p) = X * Q p := by
    have := LinearMap.congr_fun h p
    simpa [Algebra.diffOpCommutator, sub_eq_zero] using this
  refine LinearMap.ext fun p => ?_
  induction p using Polynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    simp [smul_eq_C_mul, mul_comm]
  | add p q hp hq => rw [map_add, hp, hq, map_add]
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a) X, mul_assoc, hX, ih]
    simp only [LinearMap.mulLeft_apply]
    ring

theorem mem_range_of_mem_orderLT (n : ℕ) :
    ∀ P ∈ Algebra.diffOpOrderLT (AlgHom.id k k[X]) n, P ∈ LinearMap.range (opOf k) := by
  induction n with
  | zero =>
    intro P hP
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP
    subst hP
    exact zero_mem _
  | succ n ih =>
    intro P hP
    obtain ⟨b, hb⟩ := ih _ ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hP X)
    obtain ⟨c, hc⟩ := exists_commutator_eq k b
    have h0 : Algebra.diffOpCommutator (AlgHom.id k k[X]) (P - opOf k c) X = 0 := by
      have e : Algebra.diffOpCommutator (AlgHom.id k k[X]) (P - opOf k c) X =
          Algebra.diffOpCommutator (AlgHom.id k k[X]) P X -
            Algebra.diffOpCommutator (AlgHom.id k k[X]) (opOf k c) X := by
        simp only [Algebra.diffOpCommutator, LinearMap.sub_comp, LinearMap.comp_sub]
        abel
      rw [e, hc, ← hb, sub_self]
    refine ⟨c + Finsupp.single 0 ((P - opOf k c) 1), ?_⟩
    rw [map_add, opOf_single, pow_zero, mul_one, ← eq_mEnd_of_commutator k _ h0, add_sub_cancel]

/-- The Grothendieck differential operators on `k[x]` are the `Σ aᵢ ∂ⁱ`. -/
theorem mem_diffOp_iff (P : Module.End k k[X]) :
    P ∈ Algebra.diffOp k k[X] ↔ P ∈ LinearMap.range (opOf k) := by
  constructor
  · intro hP
    exact Submodule.iSup_induction _ (motive := fun P => P ∈ LinearMap.range (opOf k))
      (show P ∈ Algebra.diffOpAlong (AlgHom.id k k[X]) from hP)
      (fun n P hP => mem_range_of_mem_orderLT k n P hP) (zero_mem _) (fun _ _ => add_mem)
  · rintro ⟨c, rfl⟩
    exact opOf_mem k c

omit [CharZero k] in
theorem opOf_apply_X_pow (c : ℕ →₀ k[X]) (m : ℕ) (hc : ∀ j < m, c j = 0) :
    opOf k c (X ^ m) = c m * (m.factorial : k[X]) := by
  simp only [opOf, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single m]
  · simp [Module.End.pow_apply, iterate_derivative_X_pow_eq_smul, Nat.descFactorial_self,
      smul_eq_C_mul, mul_comm]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · simp [hc j hj]
    · simp [Module.End.pow_apply, iterate_derivative_eq_zero (p := (X ^ m : k[X]))
        (by rw [natDegree_X_pow]; exact hj)]
  · intro hm
    simp [Finsupp.notMem_support_iff.1 hm]

/-- The `∂ⁱ` are free over `k[x]` (characteristic `0`). -/
theorem opOf_injective : Function.Injective (opOf k) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have key (m : ℕ) : c m = 0 := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have h := LinearMap.congr_fun hc (X ^ m)
      rw [opOf_apply_X_pow k c m ih, LinearMap.zero_apply] at h
      exact (mul_eq_zero.1 h).resolve_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))
  exact Finsupp.ext key

open Classical in
/-- The formal adjoint `Σ aᵢ ∂ⁱ ↦ Σ (-∂)ⁱ aᵢ` (`0` off `D(𝔸¹)`). -/
def tEnd (P : Module.End k k[X]) : Module.End k k[X] :=
  if h : P ∈ LinearMap.range (opOf k) then adjOf k h.choose else 0

theorem tEnd_opOf (c : ℕ →₀ k[X]) : tEnd k (opOf k c) = adjOf k c := by
  have h : opOf k c ∈ LinearMap.range (opOf k) := ⟨c, rfl⟩
  rw [tEnd, dif_pos h, opOf_injective k h.choose_spec]

theorem tEnd_mEnd (a : k[X]) : tEnd k (mEnd k a) = mEnd k a := by
  have := tEnd_opOf k (Finsupp.single 0 a)
  rwa [opOf_single, adjOf_single, pow_zero, pow_zero, mul_one, one_mul] at this

theorem tEnd_neg_dEnd : tEnd k (-dEnd k) = dEnd k := by
  have h₁ : mEnd k (-1) * dEnd k ^ 1 = -dEnd k := LinearMap.ext fun p => by simp
  have h₂ : (-dEnd k) ^ 1 * mEnd k (-1) = dEnd k := LinearMap.ext fun p => by simp
  have := tEnd_opOf k (Finsupp.single 1 (-1))
  rwa [opOf_single, adjOf_single, h₁, h₂] at this

theorem tEnd_mem {P : Module.End k k[X]} (hP : P ∈ Algebra.diffOp k k[X]) :
    tEnd k P ∈ Algebra.diffOp k k[X] := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k P).1 hP
  rw [tEnd_opOf]
  exact adjOf_mem k c

theorem tEnd_add {P Q : Module.End k k[X]} (hP : P ∈ Algebra.diffOp k k[X])
    (hQ : Q ∈ Algebra.diffOp k k[X]) : tEnd k (P + Q) = tEnd k P + tEnd k Q := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k P).1 hP
  obtain ⟨d, rfl⟩ := (mem_diffOp_iff k Q).1 hQ
  rw [← map_add, tEnd_opOf, tEnd_opOf, tEnd_opOf, map_add]

theorem tEnd_smul (r : k) {P : Module.End k k[X]} (hP : P ∈ Algebra.diffOp k k[X]) :
    tEnd k (r • P) = r • tEnd k P := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k P).1 hP
  rw [← map_smul, tEnd_opOf, tEnd_opOf, map_smul]

theorem tEnd_dEnd : tEnd k (dEnd k) = -dEnd k := by
  have h₁ : (-1 : k) • -dEnd k = dEnd k := LinearMap.ext fun p => by simp
  have h₂ : (-1 : k) • dEnd k = -dEnd k := LinearMap.ext fun p => by simp
  have h := tEnd_smul k (-1) (neg_mem (dEnd_mem k))
  rwa [tEnd_neg_dEnd, h₁, h₂] at h

theorem tEnd_zero : tEnd k 0 = 0 := by
  have := tEnd_opOf k 0
  rwa [map_zero, map_zero] at this

omit [CharZero k] in
theorem mEnd_mul_mEnd (a b : k[X]) : mEnd k a * mEnd k b = mEnd k (a * b) :=
  LinearMap.ext fun p => by simp

omit [CharZero k] in
/-- `∂ b = b ∂ + b'`. -/
theorem dEnd_mul_mEnd (b : k[X]) :
    dEnd k * mEnd k b = mEnd k b * dEnd k + mEnd k (derivative b) := by
  refine LinearMap.ext fun p => ?_
  simp [derivative_mul]; ring

omit [CharZero k] in
/-- `b (-∂) = (-∂) b + b'`. -/
theorem mEnd_mul_neg_dEnd (b : k[X]) :
    mEnd k b * -dEnd k = -dEnd k * mEnd k b + mEnd k (derivative b) := by
  refine LinearMap.ext fun p => ?_
  simp [derivative_mul]

theorem tEnd_mEnd_mul {Q : Module.End k k[X]} (hQ : Q ∈ Algebra.diffOp k k[X]) (b : k[X]) :
    tEnd k (mEnd k b * Q) = tEnd k Q * mEnd k b := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k Q).1 hQ
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, mul_zero, tEnd_zero, zero_mul]
  | add c d hc hd =>
    rw [map_add, mul_add, tEnd_add k (mul_mem (mEnd_mem k b) (opOf_mem k c))
      (mul_mem (mEnd_mem k b) (opOf_mem k d)), hc (opOf_mem k c), hd (opOf_mem k d),
      tEnd_add k (opOf_mem k c) (opOf_mem k d), add_mul]
  | single i a =>
    have : mEnd k b * opOf k (Finsupp.single i a) = opOf k (Finsupp.single i (b * a)) := by
      rw [opOf_single, opOf_single, ← mul_assoc, mEnd_mul_mEnd]
    rw [this, tEnd_opOf, tEnd_opOf, adjOf_single, adjOf_single, mul_assoc, mEnd_mul_mEnd,
      mul_comm a b]

theorem tEnd_dEnd_mul {Q : Module.End k k[X]} (hQ : Q ∈ Algebra.diffOp k k[X]) :
    tEnd k (dEnd k * Q) = tEnd k Q * -dEnd k := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k Q).1 hQ
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, mul_zero, tEnd_zero, zero_mul]
  | add c d hc hd =>
    rw [map_add, mul_add, tEnd_add k (mul_mem (dEnd_mem k) (opOf_mem k c))
      (mul_mem (dEnd_mem k) (opOf_mem k d)), hc (opOf_mem k c), hd (opOf_mem k d),
      tEnd_add k (opOf_mem k c) (opOf_mem k d), add_mul]
  | single i a =>
    have : dEnd k * opOf k (Finsupp.single i a) =
        opOf k (Finsupp.single (i + 1) a + Finsupp.single i (derivative a)) := by
      rw [map_add, opOf_single, opOf_single, opOf_single, pow_succ', ← mul_assoc, dEnd_mul_mEnd]
      noncomm_ring
    rw [this, tEnd_opOf, tEnd_opOf, map_add, adjOf_single, adjOf_single, adjOf_single,
      mul_assoc, mEnd_mul_neg_dEnd, pow_succ]
    noncomm_ring

theorem tEnd_dEnd_pow_mul {Q : Module.End k k[X]} (hQ : Q ∈ Algebra.diffOp k k[X]) (i : ℕ) :
    tEnd k (dEnd k ^ i * Q) = tEnd k Q * (-dEnd k) ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
  | succ i ih =>
    rw [pow_succ', mul_assoc, tEnd_dEnd_mul k (mul_mem (pow_mem (dEnd_mem k) i) hQ), ih, pow_succ,
      mul_assoc]

/-- `(PQ)^t = Q^t P^t`. -/
theorem tEnd_mul {P Q : Module.End k k[X]} (hP : P ∈ Algebra.diffOp k k[X])
    (hQ : Q ∈ Algebra.diffOp k k[X]) : tEnd k (P * Q) = tEnd k Q * tEnd k P := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k P).1 hP
  rw [tEnd_opOf]
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, zero_mul, tEnd_zero, mul_zero]
  | add c d hc hd =>
    rw [map_add, map_add, add_mul, tEnd_add k (mul_mem (opOf_mem k c) hQ)
      (mul_mem (opOf_mem k d) hQ), hc (opOf_mem k c), hd (opOf_mem k d), mul_add]
  | single i a =>
    rw [opOf_single, adjOf_single, mul_assoc,
      tEnd_mEnd_mul k (mul_mem (pow_mem (dEnd_mem k) i) hQ), tEnd_dEnd_pow_mul k hQ, mul_assoc]

theorem tEnd_neg_dEnd_pow (i : ℕ) : tEnd k ((-dEnd k) ^ i) = dEnd k ^ i := by
  induction i with
  | zero =>
    have h : (1 : Module.End k k[X]) = mEnd k 1 := LinearMap.ext fun p => by simp
    rw [pow_zero, pow_zero, h, tEnd_mEnd]
  | succ i ih =>
    rw [pow_succ, tEnd_mul k (pow_mem (neg_mem (dEnd_mem k)) i) (neg_mem (dEnd_mem k)), ih,
      tEnd_neg_dEnd, pow_succ']

/-- `(P^t)^t = P`. -/
theorem tEnd_tEnd {P : Module.End k k[X]} (hP : P ∈ Algebra.diffOp k k[X]) :
    tEnd k (tEnd k P) = P := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k P).1 hP
  rw [tEnd_opOf]
  clear hP
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, tEnd_zero]
  | add c d hc hd =>
    rw [map_add, map_add, tEnd_add k (adjOf_mem k c) (adjOf_mem k d), hc, hd]
  | single i a =>
    rw [adjOf_single, opOf_single, tEnd_mul k (pow_mem (neg_mem (dEnd_mem k)) i) (mEnd_mem k a),
      tEnd_mEnd, tEnd_neg_dEnd_pow]

omit [CharZero k] in
theorem algebraMap_eq_mEnd (r : k) :
    algebraMap k (Module.End k k[X]) r = mEnd k (C r) := by
  refine LinearMap.ext fun p => ?_
  simp [Module.algebraMap_end_apply, smul_eq_C_mul]

/-- The formal adjoint as an algebra isomorphism `D(𝔸¹)ᵐᵒᵖ ≃ D(𝔸¹)`. -/
def adjointEquiv : (Algebra.diffOp k k[X])ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k k[X] where
  toFun P := ⟨tEnd k P.unop.1, tEnd_mem k P.unop.2⟩
  invFun P := op ⟨tEnd k P.1, tEnd_mem k P.2⟩
  left_inv P := unop_injective (Subtype.ext (tEnd_tEnd k P.unop.2))
  right_inv P := Subtype.ext (tEnd_tEnd k P.2)
  map_mul' P Q := Subtype.ext (tEnd_mul k Q.unop.2 P.unop.2)
  map_add' P Q := Subtype.ext (tEnd_add k P.unop.2 Q.unop.2)
  commutes' r := Subtype.ext <| by
    change tEnd k (algebraMap k (Module.End k k[X]) r) = algebraMap k (Module.End k k[X]) r
    rw [algebraMap_eq_mEnd, tEnd_mEnd]

omit [CharZero k] in
theorem derivD_X : (derivative' : Derivation k k[X] k[X]) X = 1 := derivative_X

omit [CharZero k] in
/-- Every vector field on `𝔸¹` is `θ(x) ∂`. -/
theorem derivation_eq_smul (θ : Derivation k k[X] k[X]) :
    θ X • (derivative' : Derivation k k[X] k[X]) = θ :=
  Polynomial.derivation_ext (by
    rw [Derivation.smul_apply, derivD_X, smul_eq_mul, mul_one])

omit [CharZero k] in
theorem derivation_eq_mul (θ : Derivation k k[X] k[X]) (p : k[X]) :
    θ p = θ X * derivative p := by
  have h := DFunLike.congr_fun (derivation_eq_smul k θ) p
  rw [Derivation.smul_apply, smul_eq_mul] at h
  exact h.symm

/-- Vector fields on `𝔸¹` are free of rank one, `θ ↦ θ(x)`. -/
def derivationEquiv : Derivation k k[X] k[X] ≃ₗ[k[X]] k[X] where
  toFun θ := θ X
  invFun a := a • (derivative' : Derivation k k[X] k[X])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv θ := derivation_eq_smul k θ
  right_inv a := by
    change (a • (derivative' : Derivation k k[X] k[X])) X = a
    rw [Derivation.smul_apply, derivD_X, smul_eq_mul, mul_one]

omit [CharZero k] in
theorem finrank_derivation : Module.finrank k[X] (Derivation k k[X] k[X]) = 1 :=
  (derivationEquiv k).finrank_eq.trans (Module.finrank_self k[X])

/-- The form `dx` on `𝔸¹`. -/
def volForm : AlternatingMap k[X] (Derivation k k[X] k[X]) k[X] (Fin 1) :=
  AlternatingMap.ofSubsingleton k[X] (Derivation k k[X] k[X]) k[X] (0 : Fin 1)
    (derivationEquiv k).toLinearMap

omit [CharZero k] in
theorem volForm_apply (v : Fin 1 → Derivation k k[X] k[X]) : volForm k v = v 0 X := rfl

omit [CharZero k] in
theorem volForm_bijective : Function.Bijective (fun a : k[X] => a • volForm k) := by
  constructor
  · intro a b h
    have h' := DFunLike.congr_fun (show a • volForm k = b • volForm k from h)
      (fun _ => (derivative' : Derivation k k[X] k[X]))
    simpa only [AlternatingMap.smul_apply, volForm_apply, derivD_X, smul_eq_mul, mul_one] using h'
  · intro η
    refine ⟨η (fun _ => (derivative' : Derivation k k[X] k[X])), AlternatingMap.ext fun v => ?_⟩
    have hv : (fun i => v i X • (derivative' : Derivation k k[X] k[X])) = v :=
      funext fun i => derivation_eq_smul k (v i)
    have h : η (fun i => v i X • (derivative' : Derivation k k[X] k[X])) =
        (∏ i, v i X) • η (fun _ => (derivative' : Derivation k k[X] k[X])) :=
      η.toMultilinearMap.map_smul_univ (fun i => v i X) (fun _ => derivative')
    have hp : ∏ i, v i X = v 0 X := by
      first
        | exact Fin.prod_univ_one _
        | exact Fintype.prod_subsingleton _ 0
        | simp
    rw [hv, hp, smul_eq_mul] at h
    change η (fun _ => (derivative' : Derivation k k[X] k[X])) * v 0 X = η v
    rw [h, mul_comm]

omit [CharZero k] in
/-- `L_θ dx = θ(x)' dx`. -/
theorem volForm_lieDeriv (θ : Derivation k k[X] k[X]) :
    -(ClassicalLanglands.DeRhamForm.lieDeriv 1 θ (volForm k)) =
      (-derivative (θ X)) • volForm k := by
  refine AlternatingMap.ext fun v => ?_
  have hs : ∑ i, volForm k (Function.update v i ⁅θ, v i⁆) = θ (v 0 X) - v 0 (θ X) := by
    first
      | rw [Fin.sum_univ_one]
      | rw [Fintype.sum_subsingleton _ (0 : Fin 1)]
    rw [volForm_apply, Function.update_self, Derivation.commutator_apply]
  rw [AlternatingMap.neg_apply, lieDeriv_apply, hs, AlternatingMap.smul_apply, volForm_apply,
    smul_eq_mul, derivation_eq_mul k (v 0) (θ X)]
  ring

omit [CharZero k] in
theorem exists_volForm {n : ℕ} (hn : n = 1) :
    ∃ ω : AlternatingMap k[X] (Derivation k k[X] k[X]) k[X] (Fin n),
      Function.Bijective (fun a : k[X] => a • ω) ∧
        ∀ θ : Derivation k k[X] k[X],
          -(ClassicalLanglands.DeRhamForm.lieDeriv n θ ω) = (-derivative (θ X)) • ω := by
  subst hn
  exact ⟨volForm k, volForm_bijective k, volForm_lieDeriv k⟩

/-- `θ^t(1) = -θ(x)'`. -/
theorem adjointEquiv_apply_one (θ : Derivation k k[X] k[X]) (P : Algebra.diffOp k k[X])
    (hP : ∀ a, P.1 a = θ a) : (adjointEquiv k (op P)).1 1 = -derivative (θ X) := by
  have hE : P.1 = mEnd k (θ X) * dEnd k :=
    LinearMap.ext fun p => (hP p).trans (derivation_eq_mul k θ p)
  have h1 : tEnd k ((-dEnd k) ^ 1) = dEnd k ^ 1 := by rw [tEnd_neg_dEnd_pow]
  rw [pow_one, pow_one] at h1
  have h2 := tEnd_tEnd k (neg_mem (dEnd_mem k))
  rw [h1] at h2
  change tEnd k P.1 1 = _
  rw [hE, tEnd_mul k (mEnd_mem k _) (dEnd_mem k), tEnd_mEnd, h2]
  have hm : mEnd k (θ X) 1 = θ X := mul_one (θ X)
  have hn : ∀ p : k[X], (-dEnd k) p = -derivative p := fun p => LinearMap.neg_apply (dEnd k) p
  rw [Module.End.mul_apply]
  exact (congrArg (fun p : k[X] => (-dEnd k) p) hm).trans (hn (θ X))

/-- The side-changing datum of `𝔸¹` with `Ω = O · dx`: the formal adjoint `x^t = x`, `∂^t = -∂`
(Bernstein, *Algebraic theory of D-modules*, §1.6). -/
def sideChangePolynomial : Algebra.SideChange k k[X] where
  isFormalAdjoint := by
    obtain ⟨ω, hω, h⟩ := exists_volForm k (finrank_derivation k)
    unfold ComplementaryLemmas.DirectImage.IsFormalAdjoint
    refine ⟨ω, hω, fun θ P hP => ?_⟩
    exact (congrArg (fun a : k[X] => a • ω) (adjointEquiv_apply_one k θ P hP)).trans (h θ).symm
  adjoint := adjointEquiv k
  adjoint_of_mul a P hP := Subtype.ext <| by
    have h : P.1 = mEnd k a := LinearMap.ext hP
    change tEnd k P.1 = P.1
    rw [h, tEnd_mEnd]
  adjoint_adjoint P := Subtype.ext (tEnd_tEnd k P.2)

end Affine1

section Transport

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (e : A ≃ₐ[k] B)

/-- `P ↦ e ∘ P ∘ e⁻¹`, `End_k A ≃ End_k B`. -/
abbrev endConj : Module.End k A ≃ₐ[k] Module.End k B := e.toLinearEquiv.conjAlgEquiv k

theorem endConj_apply (P : Module.End k A) (x : B) : endConj e P x = e (P (e.symm x)) := rfl

/-- Conjugation by `e` preserves the order filtration: `[e P e⁻¹, b] = e [P, e⁻¹ b] e⁻¹`. -/
theorem endConj_mem_orderLT (n : ℕ) :
    ∀ P ∈ Algebra.diffOpOrderLT (AlgHom.id k A) n,
      endConj e P ∈ Algebra.diffOpOrderLT (AlgHom.id k B) n := by
  induction n with
  | zero =>
    intro P hP
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP ⊢
    rw [hP, map_zero]
  | succ n ih =>
    intro P hP b
    have h := ih _ ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hP (e.symm b))
    convert h using 1
    refine LinearMap.ext fun x => ?_
    simp [Algebra.diffOpCommutator]

theorem endConj_mem {P : Module.End k A} (hP : P ∈ Algebra.diffOp k A) :
    endConj e P ∈ Algebra.diffOp k B :=
  Submodule.iSup_induction _ (motive := fun P => endConj e P ∈ Algebra.diffOp k B)
    (show P ∈ Algebra.diffOpAlong (AlgHom.id k A) from hP)
    (fun n P hP => Submodule.mem_iSup_of_mem n (endConj_mem_orderLT e n P hP))
    (by rw [map_zero]; exact zero_mem _) (fun P Q hP hQ => by rw [map_add]; exact add_mem hP hQ)

/-- `D(A) ≃ D(B)`, `P ↦ e ∘ P ∘ e⁻¹`. -/
def diffOpEquiv : Algebra.diffOp k A ≃ₐ[k] Algebra.diffOp k B where
  toFun P := ⟨endConj e P.1, endConj_mem e P.2⟩
  invFun P := ⟨endConj e.symm P.1, endConj_mem e.symm P.2⟩
  left_inv P := Subtype.ext (LinearMap.ext fun x => by simp)
  right_inv P := Subtype.ext (LinearMap.ext fun x => by simp)
  map_mul' P Q := Subtype.ext (map_mul (endConj e) P.1 Q.1)
  map_add' P Q := Subtype.ext (map_add (endConj e) P.1 Q.1)
  commutes' r := Subtype.ext ((endConj e).commutes r)

theorem diffOpEquiv_apply_val (P : Algebra.diffOp k A) (x : B) :
    (diffOpEquiv e P).1 x = e (P.1 (e.symm x)) := rfl

theorem diffOpEquiv_symm_apply_val (P : Algebra.diffOp k B) (x : A) :
    ((diffOpEquiv e).symm P).1 x = e.symm (P.1 (e x)) := rfl

/-- `θ ↦ e ∘ θ ∘ e⁻¹` on vector fields. -/
def derivationConj (θ : Derivation k A A) : Derivation k B B :=
  Derivation.mk' (endConj e θ.toLinearMap) fun a b => by
    change e (θ (e.symm (a * b))) = a * e (θ (e.symm b)) + b * e (θ (e.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

theorem derivationConj_apply (θ : Derivation k A A) (x : B) :
    derivationConj e θ x = e (θ (e.symm x)) := rfl

theorem derivationConj_add (θ η : Derivation k A A) :
    derivationConj e (θ + η) = derivationConj e θ + derivationConj e η :=
  Derivation.ext fun x => by
    simp only [derivationConj_apply, Derivation.add_apply, map_add]

theorem derivationConj_smul (a : A) (θ : Derivation k A A) :
    derivationConj e (a • θ) = e a • derivationConj e θ :=
  Derivation.ext fun x => by
    simp only [derivationConj_apply, Derivation.smul_apply, smul_eq_mul, map_mul]

theorem derivationConj_lie (θ η : Derivation k A A) :
    derivationConj e ⁅θ, η⁆ = ⁅derivationConj e θ, derivationConj e η⁆ :=
  Derivation.ext fun x => by
    simp only [derivationConj_apply, Derivation.commutator_apply, map_sub,
      AlgEquiv.symm_apply_apply]

theorem derivationConj_symm (θ : Derivation k A A) :
    derivationConj e.symm (derivationConj e θ) = θ :=
  Derivation.ext fun x => by
    simp only [derivationConj_apply, AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply]

/-- `derivationConj` as an additive equivalence. -/
def derivationAddEquiv : Derivation k A A ≃+ Derivation k B B where
  toFun := derivationConj e
  invFun := derivationConj e.symm
  left_inv θ := derivationConj_symm e θ
  right_inv θ := by simpa only [AlgEquiv.symm_symm] using derivationConj_symm e.symm θ
  map_add' := derivationConj_add e

include e in
theorem finrank_derivationConj :
    Module.finrank A (Derivation k A A) = Module.finrank B (Derivation k B B) :=
  congrArg Cardinal.toNat (rank_eq_of_equiv_equiv e (derivationAddEquiv e) e.bijective
    (derivationConj_smul e))

theorem form_derivationConj_update {n : ℕ} [DecidableEq (Fin n)]
    (ω : AlternatingMap B (Derivation k B B) B (Fin n)) (v : Fin n → Derivation k A A)
    (i : Fin n) (x : Derivation k A A) :
    ω (fun j => derivationConj e (Function.update v i x j)) =
      ω (Function.update (fun j => derivationConj e (v j)) i (derivationConj e x)) :=
  congrArg ω (Function.comp_update (derivationConj e) v i x)

/-- A form on `A` moved to `B` along `e`. -/
def formConj {n : ℕ} (ω : AlternatingMap A (Derivation k A A) A (Fin n)) :
    AlternatingMap B (Derivation k B B) B (Fin n) where
  toFun v := e (ω fun j => derivationConj e.symm (v j))
  map_update_add' := by
    intro _ v i x y
    change e (ω fun j => derivationConj e.symm (Function.update v i (x + y) j)) =
      e (ω fun j => derivationConj e.symm (Function.update v i x j)) +
        e (ω fun j => derivationConj e.symm (Function.update v i y j))
    simp only [form_derivationConj_update, derivationConj_add, AlternatingMap.map_update_add,
      map_add]
  map_update_smul' := by
    intro _ v i c x
    change e (ω fun j => derivationConj e.symm (Function.update v i (c • x) j)) =
      c • e (ω fun j => derivationConj e.symm (Function.update v i x j))
    simp only [form_derivationConj_update, derivationConj_smul, AlternatingMap.map_update_smul,
      smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]
  map_eq_zero_of_eq' := by
    intro v i j h hij
    change e (ω fun l => derivationConj e.symm (v l)) = 0
    rw [ω.map_eq_zero_of_eq (fun l => derivationConj e.symm (v l))
      (congrArg (derivationConj e.symm) h) hij, map_zero]

theorem formConj_apply {n : ℕ} (ω : AlternatingMap A (Derivation k A A) A (Fin n))
    (v : Fin n → Derivation k B B) :
    formConj e ω v = e (ω fun j => derivationConj e.symm (v j)) := rfl

theorem formConj_smul {n : ℕ} (a : A) (ω : AlternatingMap A (Derivation k A A) A (Fin n)) :
    formConj e (a • ω) = e a • formConj e ω :=
  AlternatingMap.ext fun v => by
    simp only [AlternatingMap.smul_apply, formConj_apply, smul_eq_mul, map_mul]

theorem formConj_neg {n : ℕ} (ω : AlternatingMap A (Derivation k A A) A (Fin n)) :
    formConj e (-ω) = -formConj e ω :=
  AlternatingMap.ext fun v => by
    simp only [AlternatingMap.neg_apply, formConj_apply, map_neg]

theorem formConj_symm {n : ℕ} (ω : AlternatingMap A (Derivation k A A) A (Fin n)) :
    formConj e.symm (formConj e ω) = ω :=
  AlternatingMap.ext fun v => by
    simp only [formConj_apply, AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply, derivationConj_symm]

theorem formConj_bijective {n : ℕ} (ω : AlternatingMap A (Derivation k A A) A (Fin n))
    (hω : Function.Bijective (fun a : A => a • ω)) :
    Function.Bijective (fun b : B => b • formConj e ω) := by
  constructor
  · intro b c hbc
    have h := congrArg (formConj e.symm) (show b • formConj e ω = c • formConj e ω from hbc)
    simp only [formConj_smul, formConj_symm] at h
    exact e.symm.injective (hω.1 h)
  · intro η
    obtain ⟨a, ha⟩ := hω.2 (formConj e.symm η)
    have ha' : a • ω = formConj e.symm η := ha
    have hη : formConj e (formConj e.symm η) = η := by
      simpa only [AlgEquiv.symm_symm] using formConj_symm e.symm η
    refine ⟨e a, ?_⟩
    change e a • formConj e ω = η
    rw [← formConj_smul, ha', hη]

/-- The Lie derivative commutes with the transport of forms. -/
theorem lieDeriv_formConj {n : ℕ} (θ : Derivation k B B)
    (ω : AlternatingMap A (Derivation k A A) A (Fin n)) :
    ClassicalLanglands.DeRhamForm.lieDeriv n θ (formConj e ω) =
      formConj e (ClassicalLanglands.DeRhamForm.lieDeriv n (derivationConj e.symm θ) ω) := by
  refine AlternatingMap.ext fun v => ?_
  rw [lieDeriv_apply, formConj_apply, formConj_apply, lieDeriv_apply, map_sub, map_sum,
    derivationConj_apply, AlgEquiv.apply_symm_apply, AlgEquiv.symm_symm]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [formConj_apply, form_derivationConj_update]
  exact congrArg (fun x => e (ω (Function.update (fun j => derivationConj e.symm (v j)) i x)))
    (derivationConj_lie e.symm θ (v i))

/-- A side-changing datum on `A` moved to `B` along `e`: `P^t = e (e⁻¹ P e)^t e⁻¹`. -/
def sideChangeTransport (s : Algebra.SideChange k A) : Algebra.SideChange k B where
  adjoint := (AlgEquiv.op (diffOpEquiv e).symm).trans (s.adjoint.trans (diffOpEquiv e))
  adjoint_of_mul a P hP := by
    have h : s.adjoint (op ((diffOpEquiv e).symm P)) = (diffOpEquiv e).symm P :=
      s.adjoint_of_mul (e.symm a) _ fun x => by
        rw [diffOpEquiv_symm_apply_val, hP, map_mul, AlgEquiv.symm_apply_apply]
    change diffOpEquiv e (s.adjoint (op ((diffOpEquiv e).symm P))) = P
    rw [h, AlgEquiv.apply_symm_apply]
  adjoint_adjoint P := by
    change diffOpEquiv e (s.adjoint (op ((diffOpEquiv e).symm
      (diffOpEquiv e (s.adjoint (op ((diffOpEquiv e).symm P))))))) = P
    rw [AlgEquiv.symm_apply_apply, s.adjoint_adjoint, AlgEquiv.apply_symm_apply]
  isFormalAdjoint := by
    obtain ⟨ω, hω, h⟩ := s.isFormalAdjoint
    unfold ComplementaryLemmas.DirectImage.IsFormalAdjoint
    rw [← finrank_derivationConj e]
    refine ⟨formConj e ω, formConj_bijective e ω hω, fun θ P hP => ?_⟩
    have h' := congrArg (formConj e) (h (derivationConj e.symm θ) ((diffOpEquiv e).symm P)
      fun a => (diffOpEquiv_symm_apply_val e P a).trans (congrArg e.symm (hP (e a))))
    rw [formConj_smul, formConj_neg, ← lieDeriv_formConj e θ ω] at h'
    have h1 : (diffOpEquiv e (s.adjoint (op ((diffOpEquiv e).symm P)))).1 1 =
        e ((s.adjoint (op ((diffOpEquiv e).symm P))).1 1) := by
      rw [diffOpEquiv_apply_val, map_one]
    exact (congrArg (fun b : B => b • formConj e ω) h1).trans h'

theorem sideChangeTransport_adjoint (s : Algebra.SideChange k A) (P : Algebra.diffOp k B) :
    (sideChangeTransport e s).adjoint (op P) =
      diffOpEquiv e (s.adjoint (op ((diffOpEquiv e).symm P))) := rfl

end Transport

/-- `ℚ[x] ≃ MvPolynomial Unit ℚ`, `x ↦ X ()`. -/
abbrev polyEquiv : ℚ[X] ≃ₐ[ℚ] MvPolynomial Unit ℚ := (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm

/-- `∂/∂x` corresponds to `d/dx` under `MvPolynomial Unit ℚ ≃ ℚ[x]`. -/
theorem uniqueAlgEquiv_pderiv (p : MvPolynomial Unit ℚ) :
    MvPolynomial.uniqueAlgEquiv ℚ Unit (MvPolynomial.pderiv () p) =
      derivative (MvPolynomial.uniqueAlgEquiv ℚ Unit p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i ih =>
    cases i
    rw [Derivation.leibniz, MvPolynomial.pderiv_X_self, map_mul, derivative_mul, map_add, ← ih]
    simp
    ring

/-- The principal antiautomorphism of `D_X = D(ℚ^Unit)` (`X = 𝔸¹_ℚ`, `Ω_X = O_X · dx`): the
formal adjoint `Σ aᵢ ∂ⁱ ↦ Σ (-∂)ⁱ aᵢ`, `x^t = x`, `∂^t = -∂`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §11 (`X = k^n`, here `n = 1`).
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
def principalAntiautomorphismA1 : MvPolynomial.PrincipalAntiautomorphism ℚ Unit where
  toSideChange := sideChangeTransport polyEquiv (sideChangePolynomial ℚ)
  adjoint_pderiv i := by
    cases i
    have h : (diffOpEquiv polyEquiv).symm (MvPolynomial.pderiv (R := ℚ) ()).toDiffOp =
        ⟨dEnd ℚ, dEnd_mem ℚ⟩ := Subtype.ext (LinearMap.ext fun p => by
      have := uniqueAlgEquiv_pderiv (polyEquiv p)
      rw [AlgEquiv.apply_symm_apply] at this
      exact this)
    rw [sideChangeTransport_adjoint, h]
    refine Subtype.ext (LinearMap.ext fun p => ?_)
    rw [diffOpEquiv_apply_val]
    change polyEquiv (tEnd ℚ (dEnd ℚ) _) = _
    rw [tEnd_dEnd]
    change polyEquiv (-derivative _) = -MvPolynomial.pderiv () p
    rw [map_neg, neg_inj, ← AlgEquiv.apply_symm_apply polyEquiv (MvPolynomial.pderiv () p)]
    congr 1
    exact (uniqueAlgEquiv_pderiv p).symm

end RT.Witnesses.AlgebraicGeometry.DModule.DirectImageAffine
