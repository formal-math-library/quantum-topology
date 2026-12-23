import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClaspInvariant
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreClosure
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Basic

/-!
# Pairs of functionals on the completed tensor square of `U_ℏ`

Products over the two legs span the completed tensor square topologically, and two functionals
of `U_ℏ` multiply to a functional of the square.

## Main definitions

* `Canon.FormalQuantumGroup.squarePairing`: the functional of two functionals.

## Main statements

* `Canon.FormalQuantumGroup.squareLinearMap_ext`: maps out of the square are known on the legs.
* `Canon.FormalQuantumGroup.squarePairing_sandwich_left`, `squarePairing_sandwich_right`:
  multiplications in a leg.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ}

/-- Two linear maps out of the completed square into a separated module agree if they agree on
products over the legs. -/
theorem squareLinearMap_ext {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M]
    (hsep : ∀ z : M, (∀ N : ℕ, ∃ y, z = (X : PowerSeries k) ^ N • y) → z = 0)
    {F G : TensorPower a d 2 →ₗ[PowerSeries k] M}
    (hFG : ∀ x y, F (tensorLeg a d 0 x * tensorLeg a d 1 y) =
      G (tensorLeg a d 0 x * tensorLeg a d 1 y)) : F = G := by
  have hC : ∀ z : ⨂[k] _ : Fin 2, Free I k, F (tensorMk a d (C z)) = G (tensorMk a d (C z)) := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      have e : C (PiTensorProduct.tprod k f) = legSeries (0 : Fin 2) (C (f 0)) *
          legSeries (k := k) 1 (C (f 1)) := C_tprod_two f
      have hc : tensorMk a d (C (c • PiTensorProduct.tprod k f)) =
          C c • tensorMk a d (C (PiTensorProduct.tprod k f)) := by
        rw [smul_tensorMk]
        congr 1
        ext m
        simp only [scalarSeries, coeff_C, map_C, coeff_C_mul]
        split_ifs
        · exact Algebra.smul_def (R := k) (A := ⨂[k] _ : Fin 2, Free I k) c _
        · rw [mul_zero]
      rw [hc, map_smul, map_smul, e, map_mul, ← tensorLeg_mk, ← tensorLeg_mk, hFG]
    | add x y hx hy => simp [map_add, hx, hy]
  refine LinearMap.ext fun x ↦ sub_eq_zero.1 (hsep _ fun N ↦ ?_)
  obtain ⟨u, rfl⟩ := tensorMk_surjective (a := a) (d := d) x
  obtain ⟨v, hv⟩ := CoreClosure.exists_sub_sum_eq u N
  refine ⟨F (tensorMk a d v) - G (tensorMk a d v), ?_⟩
  have hX : ∀ (p : ℕ) (w : PowerSeries (⨂[k] _ : Fin 2, Free I k)),
      tensorMk a d (X ^ p * w) = (X : PowerSeries k) ^ p • tensorMk a d w := fun p w ↦ by
    rw [smul_tensorMk]
    simp [scalarSeries]
  rw [sub_eq_iff_eq_add] at hv
  rw [hv, map_add, map_add, map_add, hX, map_smul, map_smul, smul_sub]
  simp only [map_sum, hX, map_smul, hC]
  abel

/-- Two functionals of `U_ℏ` multiply to one of the completed square. -/
theorem exists_squarePairing (f g : FormalQuantumGroup a d →ₗ[PowerSeries k] PowerSeries k) :
    ∃ P : TensorPower a d 2 →ₗ[PowerSeries k] PowerSeries k,
      ∀ x y, P (tensorLeg a d 0 x * tensorLeg a d 1 y) = f x * g y := by
  obtain ⟨Φ, hΦ⟩ := exists_rootCoordinate ![f, g]
  refine ⟨{ toFun := fun z ↦ HAdic.evenPart (Φ (tensorToRoot a d 2 z))
            map_add' := fun z z' ↦ by rw [map_add, map_add, HAdic.evenPart_add]
            map_smul' := fun r z ↦ ?_ }, fun x y ↦ ?_⟩
  · rw [tensorToRoot_smul, map_smul, smul_eq_mul, (HAdic.parts_mul _ _).1,
      HAdic.evenPart_squareParameter, HAdic.oddPart_squareParameter, zero_mul, mul_zero, add_zero]
    rfl
  · change HAdic.evenPart (Φ (tensorToRoot a d 2 _)) = _
    rw [map_mul, tensorToRoot_tensorLeg, tensorToRoot_tensorLeg]
    have := hΦ ![x, y]
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_fin_one] at this
    rw [show ((0 : Fin 1).succ : Fin 2) = 1 from rfl] at this
    rw [this, HAdic.evenPart_squareParameter]

/-- The functional of the completed square that two functionals of `U_ℏ` multiply to. -/
def squarePairing (f g : FormalQuantumGroup a d →ₗ[PowerSeries k] PowerSeries k) :
    TensorPower a d 2 →ₗ[PowerSeries k] PowerSeries k :=
  (exists_squarePairing f g).choose

variable (f f' g g' : FormalQuantumGroup a d →ₗ[PowerSeries k] PowerSeries k)

@[simp]
theorem squarePairing_legs (x y : FormalQuantumGroup a d) :
    squarePairing f g (tensorLeg a d 0 x * tensorLeg a d 1 y) = f x * g y :=
  (exists_squarePairing f g).choose_spec x y

/-- Different legs commute. -/
theorem commute_tensorLeg (x y : FormalQuantumGroup a d) :
    Commute (tensorLeg a d (0 : Fin 2) x) (tensorLeg a d 1 y) := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  obtain ⟨v, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) y
  exact (commute_legSeries u v).map (tensorMk a d)

/-- The pairing is additive in the first functional. -/
theorem squarePairing_add_left (z : TensorPower a d 2) :
    squarePairing (f + f') g z = squarePairing f g z + squarePairing f' g z :=
  LinearMap.congr_fun (squareLinearMap_ext series_eq_zero
    (F := squarePairing (f + f') g) (G := squarePairing f g + squarePairing f' g)
    fun x y ↦ by simp [add_mul]) z

/-- The pairing is additive in the second functional. -/
theorem squarePairing_add_right (z : TensorPower a d 2) :
    squarePairing f (g + g') z = squarePairing f g z + squarePairing f g' z :=
  LinearMap.congr_fun (squareLinearMap_ext series_eq_zero
    (F := squarePairing f (g + g')) (G := squarePairing f g + squarePairing f g')
    fun x y ↦ by simp [mul_add]) z

/-- The pairing is linear in the first functional. -/
theorem squarePairing_smul_left (r : PowerSeries k) (z : TensorPower a d 2) :
    squarePairing (r • f) g z = r * squarePairing f g z :=
  LinearMap.congr_fun (squareLinearMap_ext series_eq_zero
    (F := squarePairing (r • f) g) (G := r • squarePairing f g)
    fun x y ↦ by simp [mul_assoc]) z

/-- The pairing is linear in the second functional. -/
theorem squarePairing_smul_right (r : PowerSeries k) (z : TensorPower a d 2) :
    squarePairing f (r • g) z = r * squarePairing f g z :=
  LinearMap.congr_fun (squareLinearMap_ext series_eq_zero
    (F := squarePairing f (r • g)) (G := r • squarePairing f g)
    fun x y ↦ by simp [mul_left_comm]) z

/-- The pairing respects differences in the first functional. -/
theorem squarePairing_sub_left (z : TensorPower a d 2) :
    squarePairing (f - f') g z = squarePairing f g z - squarePairing f' g z := by
  rw [eq_sub_iff_add_eq, ← squarePairing_add_left, sub_add_cancel]

/-- The pairing respects differences in the second functional. -/
theorem squarePairing_sub_right (z : TensorPower a d 2) :
    squarePairing f (g - g') z = squarePairing f g z - squarePairing f g' z := by
  rw [eq_sub_iff_add_eq, ← squarePairing_add_right, sub_add_cancel]

/-- Multiplications in the first leg go to the first functional. -/
theorem squarePairing_sandwich_left (u v : FormalQuantumGroup a d) (z : TensorPower a d 2) :
    squarePairing (f ∘ₗ LinearMap.mulLeft (PowerSeries k) u ∘ₗ
        LinearMap.mulRight (PowerSeries k) v) g z =
      squarePairing f g (tensorLeg a d 0 u * z * tensorLeg a d 0 v) :=
  LinearMap.congr_fun (squareLinearMap_ext series_eq_zero
    (G := squarePairing f g ∘ₗ LinearMap.mulRight (PowerSeries k) (tensorLeg a d 0 v) ∘ₗ
      LinearMap.mulLeft (PowerSeries k) (tensorLeg a d 0 u))
    fun x y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        squarePairing_legs]
      rw [mul_assoc (tensorLeg a d 0 u), mul_assoc (tensorLeg a d 0 x),
        ← (commute_tensorLeg v y).eq, ← mul_assoc (tensorLeg a d 0 x), ← map_mul,
        ← mul_assoc (tensorLeg a d 0 u), ← map_mul, squarePairing_legs]) z

/-- Multiplications in the second leg go to the second functional. -/
theorem squarePairing_sandwich_right (u v : FormalQuantumGroup a d) (z : TensorPower a d 2) :
    squarePairing f (g ∘ₗ LinearMap.mulLeft (PowerSeries k) u ∘ₗ
        LinearMap.mulRight (PowerSeries k) v) z =
      squarePairing f g (tensorLeg a d 1 u * z * tensorLeg a d 1 v) :=
  LinearMap.congr_fun (squareLinearMap_ext series_eq_zero
    (G := squarePairing f g ∘ₗ LinearMap.mulRight (PowerSeries k) (tensorLeg a d 1 v) ∘ₗ
      LinearMap.mulLeft (PowerSeries k) (tensorLeg a d 1 u))
    fun x y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        squarePairing_legs]
      rw [← mul_assoc (tensorLeg a d 1 u), ← (commute_tensorLeg x u).eq, mul_assoc,
        mul_assoc (tensorLeg a d 0 x), ← map_mul, ← map_mul, squarePairing_legs]) z

end Canon.FormalQuantumGroup

end
