import Canon.Lemmas.FurtherNotions.AbelianQKZ.Factors
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Statements.TensorFactors
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests of operators on two factors of a tensor product

A tensor product of two operators acts by one of them on each of the two factors, and the flip of
two equal factors exchanges them.  The flips of neighbours among three factors satisfy the braid
relation and do not commute; operators on disjoint pairs do.  The action is a homomorphism of
algebras, and for a family of two modules `T_{01}` is `T`.
-/

noncomputable section

open Function PiTensorProduct TensorProduct

namespace FurtherNotions.TensorFactorsSanity

section General

variable {ι R : Type*} [DecidableEq ι] [CommSemiring R] {V : ι → Type*}
  [∀ k, AddCommMonoid (V k)] [∀ k, Module R (V k)] {i j : ι} (hij : i ≠ j)

/-- **Values.** The tensor product `A ⊗ B` acts by `A` on the factor `i` and by `B` on `j`. -/
theorem onFactors_map_tprod (A : Module.End R (V i)) (B : Module.End R (V j)) (v : ∀ k, V k) :
    onFactors hij (TensorProduct.map A B) (tprod R v) =
      tprod R (update (update v i (A (v i))) j (B (v j))) :=
  AbelianQKZ.pairSlot_tprod hij _ v

/-- The action respects products and the identity. -/
theorem onFactors_mul (S T : Module.End R (V i ⊗[R] V j)) :
    onFactors hij (S * T) = onFactors hij S * onFactors hij T ∧
      onFactors hij (1 : Module.End R (V i ⊗[R] V j)) = 1 :=
  ⟨map_mul (AbelianQKZ.pairSlot hij) S T, map_one (AbelianQKZ.pairSlot hij)⟩

/-- `T_{ij}` is `(T^{21})_{ji}`. -/
theorem onFactors_symm (T : Module.End R (V i ⊗[R] V j)) :
    onFactors hij.symm ((TensorProduct.comm R (V i) (V j)).conj T) = onFactors hij T :=
  AbelianQKZ.pairSlot_comm hij T

/-- Operators on disjoint pairs of factors commute. -/
theorem commute_onFactors {k l : ι} (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (S : Module.End R (V i ⊗[R] V j)) (T : Module.End R (V k ⊗[R] V l)) :
    Commute (onFactors hij S) (onFactors hkl T) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  let D : V i ⊗[R] V j →ₗ[R] V k ⊗[R] V l →ₗ[R] ⨂[R] m, V m := TensorProduct.lift <|
    LinearMap.mk₂ R (fun x y => replacePair hkl (update (update v i x) j y))
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp [replacePair_tmul, update_comm hij, update_comm hik, update_comm hil])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp [replacePair_tmul, update_comm hij, update_comm hik, update_comm hil])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp [replacePair_tmul, update_comm hjk, update_comm hjl])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp [replacePair_tmul, update_comm hjk, update_comm hjl])
  have hD (z : V k) (w : V l) : D.flip (z ⊗ₜ w) = replacePair hij (update (update v k z) l w) :=
    TensorProduct.ext' fun x y => by
      simp [D, replacePair_tmul, update_comm hik, update_comm hil, update_comm hjk, update_comm hjl]
  have hS : onFactors hij S ∘ₗ replacePair hkl v = D (S (v i ⊗ₜ v j)) :=
    TensorProduct.ext' fun z w => by
      rw [← LinearMap.flip_apply, hD]
      simp [replacePair_tmul, AbelianQKZ.onFactors_tprod, hik, hil, hjk, hjl]
  have hT : onFactors hkl T ∘ₗ replacePair hij v = D.flip (T (v k ⊗ₜ v l)) :=
    TensorProduct.ext' fun x y => by
      simp [D, replacePair_tmul, AbelianQKZ.onFactors_tprod, hik.symm, hil.symm, hjk.symm, hjl.symm]
  change onFactors hij S (onFactors hkl T (tprod R v)) =
    onFactors hkl T (onFactors hij S (tprod R v))
  rw [AbelianQKZ.onFactors_tprod, AbelianQKZ.onFactors_tprod]
  exact (LinearMap.congr_fun hS _).trans (LinearMap.congr_fun hT _).symm

end General

/-- For a family of two modules `T_{01}` is `T`. -/
theorem exists_onFactors_eq_conj {R : Type*} [CommSemiring R] {V : Fin 2 → Type*}
    [∀ k, AddCommMonoid (V k)] [∀ k, Module R (V k)] (h : (0 : Fin 2) ≠ 1) :
    ∃ e : V 0 ⊗[R] V 1 ≃ₗ[R] ⨂[R] k, V k, (∀ v : ∀ k, V k, e (v 0 ⊗ₜ v 1) = tprod R v) ∧
      ∀ T : Module.End R (V 0 ⊗[R] V 1), onFactors h T = e.conj T := by
  have hv (v w : ∀ k, V k) : update (update v 0 (w 0)) 1 (w 1) = w := by
    funext k
    fin_cases k <;> rfl
  let p : (⨂[R] k, V k) →ₗ[R] V 0 ⊗[R] V 1 := PiTensorProduct.lift <| .mk' (fun v => v 0 ⊗ₜ v 1)
    (fun v k a b => by fin_cases k <;> simp [add_tmul, tmul_add])
    (fun v k a b => by fin_cases k <;> simp [← smul_tmul'])
  have hp (v : ∀ k, V k) : p (tprod R v) = v 0 ⊗ₜ v 1 := PiTensorProduct.lift.tprod v
  let r := replacePair (R := R) h (0 : ∀ k, V k)
  have hr (v w : ∀ k, V k) : replacePair h v (w 0 ⊗ₜ w 1) = tprod R w := by
    rw [replacePair_tmul, hv]
  have he (v : ∀ k, V k) : replacePair h v = r := TensorProduct.ext' fun x y => by
    let w : ∀ k, V k := update (update 0 0 x) 1 y
    exact (hr v w).trans (hr 0 w).symm
  refine ⟨.ofLinearMap r p (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))
    (TensorProduct.ext' fun x y => ?_), hr 0,
    fun T => PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)⟩
  · exact (congrArg r (hp v)).trans (hr 0 v)
  · exact hp _
  · change PiTensorProduct.lift _ (tprod R v) = r (T (p (tprod R v)))
    rw [PiTensorProduct.lift.tprod, hp, ← he v]
    rfl

/-- **Example.** The flip of two equal factors exchanges them. -/
theorem onFactors_comm_tprod {ι R M : Type*} [DecidableEq ι] [CommSemiring R] [AddCommMonoid M]
    [Module R M] {i j : ι} (hij : i ≠ j) (v : ι → M) :
    onFactors (V := fun _ : ι => M) hij (TensorProduct.comm R M M).toLinearMap (tprod R v) =
      tprod R (v ∘ Equiv.swap i j) := by
  refine (AbelianQKZ.pairSlot_tprod hij _ v).trans (congrArg (tprod R) (funext fun k => ?_))
  simp only [comp_apply, Equiv.swap_apply_def, update_apply]
  split_ifs with h₁ h₂ <;> simp_all

/-- On three copies of `ℤ` a number on two of the factors acts as itself. -/
theorem onFactors_smul_tprod (h : (0 : Fin 3) ≠ 1) (a : ℤ) (v : Fin 3 → ℤ) :
    onFactors (V := fun _ => ℤ) h (a • 1) (tprod ℤ v) = a • tprod ℤ v := by
  rw [AbelianQKZ.onFactors_tprod, LinearMap.smul_apply, map_smul, Module.End.one_apply,
    AbelianQKZ.replacePair_self]

/-- The flips `P_{01}` and `P_{12}` on three copies of `ℤ²` satisfy the braid relation and do not
commute. -/
theorem flip_braid (h : (0 : Fin 3) ≠ 1) (h' : (1 : Fin 3) ≠ 2)
    (P Q : Module.End ℤ (⨂[ℤ] _ : Fin 3, (Fin 2 → ℤ)))
    (hP : P = onFactors (V := fun _ => Fin 2 → ℤ) h
      (TensorProduct.comm ℤ (Fin 2 → ℤ) (Fin 2 → ℤ)).toLinearMap)
    (hQ : Q = onFactors (V := fun _ => Fin 2 → ℤ) h'
      (TensorProduct.comm ℤ (Fin 2 → ℤ) (Fin 2 → ℤ)).toLinearMap) :
    P * Q * P = Q * P * Q ∧ ¬ Commute P Q := by
  have hP (v : Fin 3 → Fin 2 → ℤ) : P (tprod ℤ v) = tprod ℤ (v ∘ Equiv.swap 0 1) :=
    hP ▸ onFactors_comm_tprod h v
  have hQ (v : Fin 3 → Fin 2 → ℤ) : Q (tprod ℤ v) = tprod ℤ (v ∘ Equiv.swap 1 2) :=
    hQ ▸ onFactors_comm_tprod h' v
  constructor
  · refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, hP, hQ, comp_assoc]
    congr 2
    decide
  · intro hc
    let f : MultilinearMap ℤ (fun _ : Fin 3 => Fin 2 → ℤ) ℤ :=
      (MultilinearMap.mkPiAlgebra ℤ (Fin 3) ℤ).compLinearMap fun k =>
        LinearMap.proj (if k = 0 then 0 else 1)
    have := congrArg (PiTensorProduct.lift f) (LinearMap.congr_fun hc
      (tprod ℤ fun k => Pi.single (if k = 1 then 0 else 1) 1))
    simp only [Module.End.mul_apply, hP, hQ, PiTensorProduct.lift.tprod] at this
    simp [f, Fin.prod_univ_three, Equiv.swap_apply_def] at this

end FurtherNotions.TensorFactorsSanity

end
