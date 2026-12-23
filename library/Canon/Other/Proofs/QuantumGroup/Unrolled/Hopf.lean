import Canon.Other.Proofs.Lemmas.HopfAlgebra.Antipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Parameter
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The unrolled quantum group of `sl₂` as a Hopf algebra

The algebra presented by the relations of `Canon.UnrolledQuantumGroup.Rel`, with its comultiplication,
counit and antipode.

## Main definitions

* `Canon.UnrolledQuantumGroup r`: the Hopf algebra, for `r ≥ 2`.
* `Canon.UnrolledQuantumGroup.Carrier r`: its algebra, with generators `E`, `F`, `H`, `K`, `Kinv`.
* `Canon.UnrolledQuantumGroup.lift`: the universal property of the algebra.
-/

noncomputable section

open TensorProduct MulOpposite

namespace Canon.UnrolledQuantumGroup

/-- The defining relations on the symbols `0, …, 4` for `E`, `F`, `H`, `K`, `K⁻¹`. -/
def freeRel (r : ℕ) : FreeAlgebra ℂ (Fin 5) → FreeAlgebra ℂ (Fin 5) → Prop :=
  Rel r (FreeAlgebra.ι ℂ 0) (FreeAlgebra.ι ℂ 1) (FreeAlgebra.ι ℂ 2) (FreeAlgebra.ι ℂ 3)
    (FreeAlgebra.ι ℂ 4)

/-- The carrier of the restricted unrolled quantum group `Ū^H_q sl(2)` at `q = exp (π i / r)`:
the complex algebra with generators `E`, `F`, `H`, `K`, `K⁻¹` presented by the relations `Rel`.
Its Hopf algebra structure, for `r ≥ 2`, is `UnrolledQuantumGroup.instHopfAlgebra`, and with it
the bundled `UnrolledQuantumGroup r`. -/
def Carrier (r : ℕ) : Type :=
  RingQuot (freeRel r)

variable {r : ℕ}

instance : Ring (Carrier r) := inferInstanceAs (Ring (RingQuot (freeRel r)))

instance : Algebra ℂ (Carrier r) :=
  inferInstanceAs (Algebra ℂ (RingQuot (freeRel r)))

variable (r) in
/-- The quotient map from the free algebra. -/
def mk : FreeAlgebra ℂ (Fin 5) →ₐ[ℂ] Carrier r :=
  RingQuot.mkAlgHom ℂ (freeRel r)

/-- The generator `E`. -/
def E : Carrier r := mk r (FreeAlgebra.ι ℂ 0)

/-- The generator `F`. -/
def F : Carrier r := mk r (FreeAlgebra.ι ℂ 1)

/-- The generator `H`. -/
def H : Carrier r := mk r (FreeAlgebra.ι ℂ 2)

/-- The generator `K`. -/
def K : Carrier r := mk r (FreeAlgebra.ι ℂ 3)

/-- The generator `K⁻¹`. -/
def Kinv : Carrier r := mk r (FreeAlgebra.ι ℂ 4)

lemma mk_rel {a b : FreeAlgebra ℂ (Fin 5)} (h : freeRel r a b) : mk r a = mk r b :=
  RingQuot.mkAlgHom_rel ℂ h

/-- The generators satisfy the defining relations. -/
lemma eq_of_rel {a b : Carrier r} (h : Rel r E F H K Kinv a b) : a = b := by
  cases h
  case K_mul_Kinv => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .K_mul_Kinv
  case Kinv_mul_K => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .Kinv_mul_K
  case H_mul_K => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .H_mul_K
  case H_mul_Kinv => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .H_mul_Kinv
  case H_E => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .H_E
  case H_F => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .H_F
  case K_E => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .K_E
  case K_F => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .K_F
  case E_F => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .E_F
  case E_pow => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .E_pow
  case F_pow => simpa [E, F, H, K, Kinv] using mk_rel (r := r) .F_pow

@[simp] lemma K_mul_Kinv : (K : Carrier r) * Kinv = 1 := eq_of_rel .K_mul_Kinv

@[simp] lemma Kinv_mul_K : (Kinv : Carrier r) * K = 1 := eq_of_rel .Kinv_mul_K

lemma H_mul_K : (H : Carrier r) * K = K * H := eq_of_rel .H_mul_K

lemma H_mul_Kinv : (H : Carrier r) * Kinv = Kinv * H := eq_of_rel .H_mul_Kinv

lemma H_mul_E : (H : Carrier r) * E = E * H + (2 : ℂ) • E := by
  rw [← eq_of_rel .H_E]; abel

lemma H_mul_F : (H : Carrier r) * F = F * H - (2 : ℂ) • F := by
  rw [sub_eq_add_neg, ← eq_of_rel .H_F]; abel

lemma K_mul_E : (K : Carrier r) * E = qPow r 2 • (E * K) := by
  rw [← smul_mul_assoc, ← eq_of_rel .K_E, mul_assoc, Kinv_mul_K, mul_one]

lemma K_mul_F : (K : Carrier r) * F = qPow r (-2) • (F * K) := by
  rw [← smul_mul_assoc, ← eq_of_rel .K_F, mul_assoc, Kinv_mul_K, mul_one]

lemma Kinv_mul_E : (Kinv : Carrier r) * E = qPow r (-2) • (E * Kinv) := by
  have h := congrArg (fun x => Kinv * x * Kinv) (K_mul_E (r := r))
  simp only [← mul_assoc, Kinv_mul_K, one_mul, mul_smul_comm, smul_mul_assoc] at h
  rw [mul_assoc (Kinv * E), K_mul_Kinv, mul_one] at h
  rw [h, smul_smul, ← qPow_add, neg_add_cancel, qPow_zero, one_smul]

lemma Kinv_mul_F : (Kinv : Carrier r) * F = qPow r 2 • (F * Kinv) := by
  have h := congrArg (fun x => Kinv * x * Kinv) (K_mul_F (r := r))
  simp only [← mul_assoc, Kinv_mul_K, one_mul, mul_smul_comm, smul_mul_assoc] at h
  rw [mul_assoc (Kinv * F), K_mul_Kinv, mul_one] at h
  rw [h, smul_smul, ← qPow_add, add_neg_cancel, qPow_zero, one_smul]

lemma E_mul_F : (E : Carrier r) * F = F * E + (qBracket r 1)⁻¹ • (K - Kinv) := by
  rw [← eq_of_rel .E_F]; abel

@[simp] lemma E_pow : (E : Carrier r) ^ r = 0 := eq_of_rel .E_pow

@[simp] lemma F_pow : (F : Carrier r) ^ r = 0 := eq_of_rel .F_pow

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Elements of an algebra that satisfy the defining relations give a homomorphism from the
unrolled quantum group. -/
def lift (e f h κ κ' : A) (w : ∀ ⦃a b⦄, Rel r e f h κ κ' a b → a = b) :
    Carrier r →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ ![e, f, h, κ, κ'], fun a b hab => by
    refine w ?_
    simpa using hab.map (FreeAlgebra.lift ℂ ![e, f, h, κ, κ'])⟩

section

variable (e f h κ κ' : A) (w : ∀ ⦃a b⦄, Rel r e f h κ κ' a b → a = b)

@[simp] lemma lift_E : lift e f h κ κ' w E = e :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] lemma lift_F : lift e f h κ κ' w F = f :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] lemma lift_H : lift e f h κ κ' w H = h :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] lemma lift_K : lift e f h κ κ' w K = κ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] lemma lift_Kinv : lift e f h κ κ' w Kinv = κ' :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

end

/-- Two homomorphisms that agree on the generators are equal. -/
@[ext] lemma algHom_ext {φ ψ : Carrier r →ₐ[ℂ] A} (hE : φ E = ψ E)
    (hF : φ F = ψ F) (hH : φ H = ψ H) (hK : φ K = ψ K) (hKinv : φ Kinv = ψ Kinv) : φ = ψ := by
  refine RingQuot.ringQuot_ext' ℂ φ ψ (FreeAlgebra.hom_ext (funext fun i => ?_))
  fin_cases i
  exacts [hE, hF, hH, hK, hKinv]

/-- The generators generate the algebra. -/
lemma adjoin_generators :
    Algebra.adjoin ℂ ({E, F, H, K, Kinv} : Set (Carrier r)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (freeRel r) x
  induction x using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | grade1 s =>
    refine Algebra.subset_adjoin ?_
    fin_cases s
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr rfl)))]
  | mul a b ha hb =>
    rw [map_mul]; exact mul_mem (ha Algebra.mem_top) (hb Algebra.mem_top)
  | add a b ha hb =>
    rw [map_add]; exact add_mem (ha Algebra.mem_top) (hb Algebra.mem_top)

/-! ### The images of the generators under the structure maps -/

section StructureMaps

lemma E_mul_Kinv_pow : (-(E * Kinv) : Carrier r) ^ r = 0 := by
  obtain ⟨d, hd⟩ := exists_mul_pow_of_qcomm (Kinv_mul_E (r := r)) r
  rw [neg_pow, hd, E_pow, zero_mul, smul_zero, mul_zero]

lemma K_mul_F_pow : (-(K * F) : Carrier r) ^ r = 0 := by
  obtain ⟨d, hd⟩ := exists_mul_pow_of_qcomm (x := (F : Carrier r)) (y := K)
    (K_mul_F (r := r)) r
  rw [neg_pow, K_mul_F, smul_pow, hd, F_pow, zero_mul, smul_zero, smul_zero, mul_zero]

variable [r.AtLeastTwo]

/-- The elements prescribed for the comultiplication satisfy the defining relations. -/
theorem comul_rel ⦃a b : Carrier r ⊗[ℂ] Carrier r⦄
    (h : Rel r ((1 : Carrier r) ⊗ₜ[ℂ] E + E ⊗ₜ K)
      ((Kinv : Carrier r) ⊗ₜ[ℂ] F + F ⊗ₜ 1)
      ((H : Carrier r) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ H) ((K : Carrier r) ⊗ₜ[ℂ] K)
      ((Kinv : Carrier r) ⊗ₜ[ℂ] Kinv) a b) : a = b := by
  cases h
  case K_mul_Kinv => simp [Algebra.TensorProduct.one_def]
  case Kinv_mul_K => simp [Algebra.TensorProduct.one_def]
  case H_mul_K => simp [add_mul, mul_add, H_mul_K]
  case H_mul_Kinv => simp [add_mul, mul_add, H_mul_Kinv]
  case H_E =>
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, H_mul_E,
      H_mul_K, tmul_add, add_tmul, tmul_smul, ← smul_tmul', smul_add]
    module
  case H_F =>
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, H_mul_F,
      H_mul_Kinv, tmul_sub, sub_tmul, tmul_smul, ← smul_tmul', smul_add]
    module
  case K_E =>
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, K_mul_Kinv,
      K_mul_E, smul_mul_assoc, mul_assoc, tmul_smul, ← smul_tmul', smul_add]
  case K_F =>
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, K_mul_Kinv,
      K_mul_F, smul_mul_assoc, mul_assoc, tmul_smul, ← smul_tmul', smul_add, one_mul]
  case E_F =>
    have hc : (E * Kinv : Carrier r) ⊗ₜ[ℂ] (K * F : Carrier r) =
        (Kinv * E : Carrier r) ⊗ₜ[ℂ] (F * K : Carrier r) := by
      rw [Kinv_mul_E, K_mul_F, tmul_smul, ← smul_tmul']
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hc,
      E_mul_F, tmul_add, add_tmul, tmul_smul, ← smul_tmul', tmul_sub, sub_tmul, smul_sub]
    module
  case E_pow =>
    rw [add_pow_self_of_qcomm (r := r), Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, E_pow, tmul_zero, zero_tmul, add_zero]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, K_mul_E, tmul_smul]
  case F_pow =>
    rw [add_comm, add_pow_self_of_qcomm (r := r), Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, F_pow, tmul_zero, zero_tmul, add_zero]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Kinv_mul_F, ← smul_tmul']

omit [r.AtLeastTwo] in
/-- The scalars prescribed for the counit satisfy the defining relations. -/
theorem counit_rel (hr : r ≠ 0) ⦃a b : ℂ⦄ (h : Rel r (0 : ℂ) 0 0 1 1 a b) : a = b := by
  cases h <;> simp [zero_pow hr]

omit [r.AtLeastTwo] in
/-- The elements prescribed for the antipode satisfy the defining relations in the opposite
algebra. -/
theorem antipode_rel ⦃a b : (Carrier r)ᵐᵒᵖ⦄
    (h : Rel r (op (-(E * Kinv) : Carrier r))
      (op (-(K * F) : Carrier r)) (op (-H : Carrier r))
      (op (Kinv : Carrier r)) (op (K : Carrier r)) a b) : a = b := by
  apply unop_injective
  cases h
  case K_mul_Kinv => simp
  case Kinv_mul_K => simp
  case H_mul_K => simp [H_mul_Kinv]
  case H_mul_Kinv => simp [H_mul_K]
  case H_E =>
    simp only [unop_sub, unop_mul, unop_op, unop_smul, neg_mul, mul_neg, neg_neg]
    rw [← mul_assoc H, H_mul_E, add_mul, smul_mul_assoc, mul_assoc E H, H_mul_Kinv, mul_assoc E]
    module
  case H_F =>
    simp only [unop_sub, unop_mul, unop_op, unop_smul, unop_neg, neg_mul, mul_neg, neg_neg]
    rw [← mul_assoc H, H_mul_K, mul_assoc K H, H_mul_F, mul_sub, mul_smul_comm, mul_assoc K F]
    module
  case K_E =>
    simp only [unop_mul, unop_op, unop_smul, neg_mul, mul_neg, smul_neg]
    simp only [← mul_assoc]
    rw [K_mul_E, smul_mul_assoc, mul_assoc E K, K_mul_Kinv, mul_one, smul_mul_assoc]
  case K_F =>
    simp only [unop_mul, unop_op, unop_smul, neg_mul, mul_neg, smul_neg, mul_assoc]
    conv_lhs => rw [← mul_assoc K F, K_mul_F, smul_mul_assoc, mul_assoc F, K_mul_Kinv, mul_one,
      mul_smul_comm]
  case E_F =>
    simp only [unop_sub, unop_mul, unop_op, unop_smul, neg_mul, mul_neg, neg_neg]
    have h₁ : (K * F * (E * Kinv) : Carrier r) = K * (F * E) * Kinv := by
      simp only [mul_assoc]
    have h₂ : (E * Kinv * (K * F) : Carrier r) = E * F := by
      rw [mul_assoc, ← mul_assoc Kinv, Kinv_mul_K, one_mul]
    have h₃ : (K * (F * E) * Kinv : Carrier r) = F * E := by
      rw [← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc F K E, K_mul_E, mul_smul_comm,
        smul_smul, ← qPow_add, neg_add_cancel, qPow_zero, one_smul, ← mul_assoc, mul_assoc (F * E),
        K_mul_Kinv, mul_one]
    rw [h₁, h₂, h₃, E_mul_F]
    module
  case E_pow => simp [E_mul_Kinv_pow]
  case F_pow => simp [K_mul_F_pow]

end StructureMaps

variable (r) [r.AtLeastTwo]

/-- The comultiplication as an algebra homomorphism. -/
def comulHom : Carrier r →ₐ[ℂ] Carrier r ⊗[ℂ] Carrier r :=
  lift _ _ _ _ _ (comul_rel (r := r))

/-- The counit as an algebra homomorphism. -/
def counitHom : Carrier r →ₐ[ℂ] ℂ := lift _ _ _ _ _ (counit_rel (NeZero.ne r))

/-- The antipode as a homomorphism to the opposite algebra. -/
def antipodeHom : Carrier r →ₐ[ℂ] (Carrier r)ᵐᵒᵖ :=
  lift _ _ _ _ _ (antipode_rel (r := r))

/-- The bialgebra structure of the unrolled quantum group. -/
instance instBialgebra : Bialgebra ℂ (Carrier r) :=
  Bialgebra.ofAlgHom (comulHom r) (counitHom r)
    (by ext <;> simp [comulHom, tmul_add, add_tmul, Algebra.TensorProduct.one_def, add_assoc])
    (by ext <;> simp [comulHom, counitHom])
    (by ext <;> simp [comulHom, counitHom])

/-- The restricted unrolled quantum group `Ū^H_q sl(2)` as a Hopf algebra: the Hopf algebra
`U^H_q sl(2)` modulo the relations `E ^ r = F ^ r = 0`. Its structure maps are given on the
generators by `Δ E = 1 ⊗ E + E ⊗ K`, `Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `H` primitive, `K` group-like, with
antipode `E ↦ -E K⁻¹`, `F ↦ -K F`, `H ↦ -H`, `K ↦ K⁻¹`.


-/
instance instHopfAlgebra : HopfAlgebra ℂ (Carrier r) where
  antipode := antiEnd (antipodeHom r)
  mul_antipode_rTensor_comul := by
    refine mul_antiEnd_rTensor_comul _ adjoin_generators ?_
    rintro a (rfl | rfl | rfl | rfl | rfl) <;>
      show LinearMap.mul' ℂ _ (LinearMap.rTensor _ _ (comulHom r _)) =
        algebraMap ℂ _ (counitHom r _)
    all_goals simp [comulHom, counitHom, antipodeHom, mul_assoc]
  mul_antipode_lTensor_comul := by
    refine mul_antiEnd_lTensor_comul _ adjoin_generators ?_
    rintro a (rfl | rfl | rfl | rfl | rfl) <;>
      show LinearMap.mul' ℂ _ (LinearMap.lTensor _ _ (comulHom r _)) =
        algebraMap ℂ _ (counitHom r _)
    all_goals simp [comulHom, counitHom, antipodeHom, ← mul_assoc]

variable {r}

variable (r) in
/-- The restricted unrolled quantum group `Ū^H_q sl(2)` at `q = exp (π i / r)`, as a Hopf algebra:
the algebra presented by `E`, `F`, `H`, `K`, `K⁻¹` and the relations `Rel`, with the structure maps
of `instHopfAlgebra`.


-/
abbrev _root_.Canon.UnrolledQuantumGroup : HopfAlgCat ℂ := HopfAlgCat.of ℂ (Carrier r)

@[simp] lemma comul_E : Coalgebra.comul (R := ℂ) (E : Carrier r) =
    (1 : Carrier r) ⊗ₜ[ℂ] E + E ⊗ₜ[ℂ] K :=
  lift_E _ _ _ _ _ (comul_rel (r := r))

@[simp] lemma comul_F : Coalgebra.comul (R := ℂ) (F : Carrier r) =
    (Kinv : Carrier r) ⊗ₜ[ℂ] F + F ⊗ₜ[ℂ] 1 :=
  lift_F _ _ _ _ _ (comul_rel (r := r))

@[simp] lemma comul_H : Coalgebra.comul (R := ℂ) (H : Carrier r) =
    (H : Carrier r) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] H :=
  lift_H _ _ _ _ _ (comul_rel (r := r))

@[simp] lemma comul_K : Coalgebra.comul (R := ℂ) (K : Carrier r) =
    (K : Carrier r) ⊗ₜ[ℂ] K :=
  lift_K _ _ _ _ _ (comul_rel (r := r))

@[simp] lemma comul_Kinv : Coalgebra.comul (R := ℂ) (Kinv : Carrier r) =
    (Kinv : Carrier r) ⊗ₜ[ℂ] Kinv :=
  lift_Kinv _ _ _ _ _ (comul_rel (r := r))

@[simp] lemma counit_E : Coalgebra.counit (R := ℂ) (E : Carrier r) = 0 :=
  lift_E _ _ _ _ _ (counit_rel (NeZero.ne r))

@[simp] lemma counit_F : Coalgebra.counit (R := ℂ) (F : Carrier r) = 0 :=
  lift_F _ _ _ _ _ (counit_rel (NeZero.ne r))

@[simp] lemma counit_H : Coalgebra.counit (R := ℂ) (H : Carrier r) = 0 :=
  lift_H _ _ _ _ _ (counit_rel (NeZero.ne r))

@[simp] lemma counit_K : Coalgebra.counit (R := ℂ) (K : Carrier r) = 1 :=
  lift_K _ _ _ _ _ (counit_rel (NeZero.ne r))

@[simp] lemma counit_Kinv : Coalgebra.counit (R := ℂ) (Kinv : Carrier r) = 1 :=
  lift_Kinv _ _ _ _ _ (counit_rel (NeZero.ne r))

@[simp] lemma antipode_E :
    HopfAlgebra.antipode ℂ (E : Carrier r) = -(E * Kinv) :=
  congrArg unop (lift_E _ _ _ _ _ (antipode_rel (r := r)))

@[simp] lemma antipode_F : HopfAlgebra.antipode ℂ (F : Carrier r) = -(K * F) :=
  congrArg unop (lift_F _ _ _ _ _ (antipode_rel (r := r)))

@[simp] lemma antipode_H : HopfAlgebra.antipode ℂ (H : Carrier r) = -H :=
  congrArg unop (lift_H _ _ _ _ _ (antipode_rel (r := r)))

@[simp] lemma antipode_K : HopfAlgebra.antipode ℂ (K : Carrier r) = Kinv :=
  congrArg unop (lift_K _ _ _ _ _ (antipode_rel (r := r)))

@[simp] lemma antipode_Kinv : HopfAlgebra.antipode ℂ (Kinv : Carrier r) = K :=
  congrArg unop (lift_Kinv _ _ _ _ _ (antipode_rel (r := r)))

end Canon.UnrolledQuantumGroup
