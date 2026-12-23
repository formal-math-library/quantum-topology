import Canon.AlgebraicGeometry.DModule.DirectImage
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Derivation

noncomputable section

open Polynomial MulOpposite

universe u

namespace RT.Witnesses.AlgebraicGeometry.DModule.DirectImage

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

theorem opOf_single (i : ℕ) (a : k[X]) : opOf k (Finsupp.single i a) = mEnd k a * dEnd k ^ i := by
  simp [opOf]; rfl

theorem adjOf_single (i : ℕ) (a : k[X]) :
    adjOf k (Finsupp.single i a) = (-dEnd k) ^ i * mEnd k a := by
  simp [adjOf]; rfl

theorem mEnd_mem (a : k[X]) : mEnd k a ∈ Algebra.diffOp k k[X] :=
  Submodule.mem_iSup_of_mem 1 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp [Algebra.diffOpCommutator]; ring

theorem dEnd_mem : dEnd k ∈ Algebra.diffOp k k[X] :=
  Submodule.mem_iSup_of_mem 2 <| (Algebra.mem_diffOpOrderLT_succ _ 1 _).2 fun b =>
    (Algebra.mem_diffOpOrderLT_succ _ 0 _).2 fun c => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x => ?_
      simp [Algebra.diffOpCommutator, derivative_mul]; ring

theorem opOf_mem (c : ℕ →₀ k[X]) : opOf k c ∈ Algebra.diffOp k k[X] := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add c d hc hd => rw [map_add]; exact add_mem hc hd
  | single i a => rw [opOf_single]; exact mul_mem (mEnd_mem k a) (pow_mem (dEnd_mem k) i)

theorem adjOf_mem (c : ℕ →₀ k[X]) : adjOf k c ∈ Algebra.diffOp k k[X] := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add c d hc hd => rw [map_add]; exact add_mem hc hd
  | single i a =>
    rw [adjOf_single]; exact mul_mem (pow_mem (neg_mem (dEnd_mem k)) i) (mEnd_mem k a)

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

theorem mEnd_mul_mEnd (a b : k[X]) : mEnd k a * mEnd k b = mEnd k (a * b) :=
  LinearMap.ext fun p => by simp

/-- `∂ b = b ∂ + b'`. -/
theorem dEnd_mul_mEnd (b : k[X]) :
    dEnd k * mEnd k b = mEnd k b * dEnd k + mEnd k (derivative b) := by
  refine LinearMap.ext fun p => ?_
  simp [derivative_mul]; ring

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

/-- The vector fields on `𝔸¹` are free of rank one: `θ ↦ θ(x)`. -/
def derivationEquiv : Derivation k k[X] k[X] ≃ₗ[k[X]] k[X] where
  toFun θ := θ X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := mkDerivation k a
  left_inv θ := derivation_ext (by
    change mkDerivation k (θ X) X = θ X
    rw [mkDerivation_X])
  right_inv a := by
    change mkDerivation k a X = a
    rw [mkDerivation_X]

theorem finrank_derivation : Module.finrank k[X] (Derivation k k[X] k[X]) = 1 := by
  rw [LinearEquiv.finrank_eq (derivationEquiv k), Module.finrank_self]

/-- The adjoint of the vector field `a ∂` takes `1` to `-a'`. -/
theorem tEnd_derivation_one (θ : Derivation k k[X] k[X]) (P : Module.End k k[X])
    (hP : ∀ a, P a = θ a) : tEnd k P 1 = -derivative (θ X) := by
  have hθ : θ = mkDerivation k (θ X) := derivation_ext (by rw [mkDerivation_X])
  have h : P = mEnd k (θ X) * dEnd k := LinearMap.ext fun p => by
    calc P p = θ p := hP p
      _ = mkDerivation k (θ X) p := congrArg (fun D : Derivation k k[X] k[X] => D p) hθ
      _ = derivative p • θ X := by rw [mkDerivation_apply]
      _ = θ X * derivative p := by rw [smul_eq_mul, mul_comm]
  rw [h, tEnd_mul k (mEnd_mem k _) (dEnd_mem k), tEnd_dEnd, tEnd_mEnd]
  have h1 : mEnd k (θ X) 1 = θ X := by rw [LinearMap.mulLeft_apply, mul_one]
  have h2 : ∀ (S T : Module.End k k[X]) (p : k[X]), (S * T) p = S (T p) := fun _ _ _ => rfl
  have h3 : ∀ (S : Module.End k k[X]) (p : k[X]), (-S) p = -(S p) :=
    fun S p => LinearMap.neg_apply S p
  exact (h2 (-dEnd k) (mEnd k (θ X)) 1).trans
    ((congrArg (fun p : k[X] => (-dEnd k) p) h1).trans (h3 (dEnd k) (θ X)))

section Coordinate

variable {A : Type u} [CommRing A] [Algebra k A]

/-- The one-form `dx`: `θ ↦ θ(x)`. -/
def evalForm (x : A) : AlternatingMap A (Derivation k A A) A (Fin 1) :=
  AlternatingMap.ofSubsingleton A (Derivation k A A) A (0 : Fin 1)
    { toFun := fun θ => θ x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem smul_evalForm_apply (x c : A) (v : Fin 1 → Derivation k A A) :
    (c • evalForm k x) v = c * v 0 x := rfl

/-- If `D` is a basis of the vector fields, dual to `dx`, a one-form is determined by its value
at `D`. -/
theorem form_apply {x : A} {D : Derivation k A A} (hx : ∀ θ : Derivation k A A, θ = θ x • D)
    (η : AlternatingMap A (Derivation k A A) A (Fin 1)) (v : Fin 1 → Derivation k A A) :
    η v = v 0 x * η.curryLeft D ![] := by
  have hv : v = ![v 0] := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rfl
  have h : η.curryLeft (v 0) = v 0 x • η.curryLeft D :=
    (congrArg (fun y => η.curryLeft y) (hx (v 0))).trans (η.curryLeft.map_smul (v 0 x) D)
  calc η v = η.curryLeft (v 0) ![] := congrArg (fun w => η w) hv
    _ = (v 0 x • η.curryLeft D) ![] := by rw [h]
    _ = v 0 x * η.curryLeft D ![] := rfl

theorem bijective_smul_evalForm {x : A} {D : Derivation k A A} (hD : D x = 1)
    (hx : ∀ θ : Derivation k A A, θ = θ x • D) :
    Function.Bijective fun a : A => a • evalForm k x := by
  constructor
  · intro a b hab
    have h : a * D x = b * D x := DFunLike.congr_fun hab (fun _ => D)
    rwa [hD, mul_one, mul_one] at h
  · intro η
    have e : η.curryLeft D ![] • evalForm k x = η := DFunLike.ext _ _ fun v => by
      rw [smul_evalForm_apply, form_apply k hx η v, mul_comm]
    exact ⟨η.curryLeft D ![], e⟩

theorem smul_evalForm_eq_neg {x : A} {D : Derivation k A A}
    (hx : ∀ θ : Derivation k A A, θ = θ x • D) {c : A}
    {η : AlternatingMap A (Derivation k A A) A (Fin 1)} (h : η.curryLeft D ![] = -c) :
    c • evalForm k x = -η := DFunLike.ext _ _ fun v => by
  have hneg : (-η) v = -(η v) := rfl
  rw [hneg, form_apply k hx η v, h, smul_evalForm_apply, mul_neg, neg_neg, mul_comm]

/-- On a curve with a coordinate `x`, an adjoint that takes a vector field `θ = θ(x) D` to an operator
with value `-D(θ(x))` at `1` is the formal adjoint for `dx`. -/
theorem isFormalAdjoint_of_coordinate (h : Module.finrank A (Derivation k A A) = 1)
    {x : A} {D : Derivation k A A} (hD : D x = 1) (hx : ∀ θ : Derivation k A A, θ = θ x • D)
    (t : (Algebra.diffOp k A)ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k A)
    (ht : ∀ (θ : Derivation k A A) (P : Algebra.diffOp k A), (∀ a, P.1 a = θ a) →
      (t (op P)).1 1 = -(D (θ x))) :
    ComplementaryLemmas.DirectImage.IsFormalAdjoint t := by
  unfold ComplementaryLemmas.DirectImage.IsFormalAdjoint
  rw [h]
  refine ⟨evalForm k x, bijective_smul_evalForm k hD hx, fun θ P hP =>
    smul_evalForm_eq_neg k hx ?_⟩
  rw [@ClassicalLanglands.DeRhamForm.curryLeft_lieDeriv, AlternatingMap.sub_apply,
    @ClassicalLanglands.DeRhamForm.lieDeriv_zero_apply]
  change θ (D x) - (θ (D x) - D (θ x)) = _
  rw [sub_sub_cancel]
  exact neg_eq_iff_eq_neg.mp (ht θ P hP).symm

end Coordinate

theorem mkDerivation_one_apply (p : k[X]) :
    mkDerivation k (1 : k[X]) p = derivative p := by
  rw [mkDerivation_apply, smul_eq_mul, mul_one]

/-- The adjoint `x^t = x`, `∂^t = -∂` belongs to the volume form `dx`. -/
theorem isFormalAdjoint_adjointEquiv :
    ComplementaryLemmas.DirectImage.IsFormalAdjoint (adjointEquiv k) := by
  have hD : mkDerivation k (1 : k[X]) X = 1 := by rw [mkDerivation_X]
  have hx : ∀ θ : Derivation k k[X] k[X], θ = θ X • mkDerivation k (1 : k[X]) := fun θ =>
    derivation_ext (by rw [Derivation.smul_apply, mkDerivation_X, smul_eq_mul, mul_one])
  refine isFormalAdjoint_of_coordinate k (A := k[X]) (finrank_derivation k) hD hx
    (adjointEquiv k) fun θ P hP => ?_
  change tEnd k P.1 1 = _
  rw [tEnd_derivation_one k θ P.1 hP, mkDerivation_one_apply]

/-- The side-changing datum of `𝔸¹` with `Ω = O · dx`: the formal adjoint `x^t = x`, `∂^t = -∂`
(Bernstein, *Algebraic theory of D-modules*, §1.6). -/
def sideChangePolynomial : Algebra.SideChange k k[X] where
  adjoint := adjointEquiv k
  adjoint_of_mul a P hP := Subtype.ext <| by
    have h : P.1 = mEnd k a := LinearMap.ext hP
    change tEnd k P.1 = P.1
    rw [h, tEnd_mEnd]
  adjoint_adjoint P := Subtype.ext (tEnd_tEnd k P.2)
  isFormalAdjoint := isFormalAdjoint_adjointEquiv k

/-- The side-changing datum of `𝔸¹_ℚ = Spec ℚ[x]` with `Ω = O · dx`: the formal adjoint of
`D(𝔸¹_ℚ)`, `x^t = x`, `∂^t = -∂` (Bernstein, *Algebraic theory of D-modules*, §1.6). -/
def adjointA1 : Algebra.SideChange ℚ ℚ[X] := sideChangePolynomial ℚ

/-- The datum is not the identity: `∂^t = -∂` in `D(𝔸¹_ℚ)`. -/
theorem adjointA1_derivative :
    (adjointA1.adjoint (op ⟨dEnd ℚ, dEnd_mem ℚ⟩)).1 = -dEnd ℚ := by
  change tEnd ℚ (dEnd ℚ) = -dEnd ℚ
  exact tEnd_dEnd ℚ

end RT.Witnesses.AlgebraicGeometry.DModule.DirectImage
