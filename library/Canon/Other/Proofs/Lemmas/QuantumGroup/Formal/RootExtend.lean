import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Extension of linear maps from `U_ℏ` to `U_√ℏ`

`U_√ℏ` is `U_ℏ ⊕ √ℏ U_ℏ`, so a `k⟦ℏ⟧`-linear map of `U_ℏ` to itself extends to a
`k⟦√ℏ⟧`-linear map of `U_√ℏ`.

## Main definitions

* `Canon.FormalQuantumGroup.oddValue`: the odd half of an element of `U_√ℏ`.
* `Canon.FormalQuantumGroup.rootExtend`: the extension of a linear map.

## Main statements

* `Canon.FormalQuantumGroup.rootLeg_evenValue_add`: an element is the sum of its halves.
* `Canon.FormalQuantumGroup.rootExtend_rootLeg`: the extension extends.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ}

omit [Algebra ℚ k] in
/-- The substitution `ℏ ↦ ℏ ^ 2` takes sums to sums. -/
theorem hasAdicSum_squareParameter {ι : Type*} {f : ι → PowerSeries k} {x : PowerSeries k}
    (h : HasAdicSum (X : PowerSeries k) f x) :
    HasAdicSum (X : PowerSeries k) (fun i ↦ HAdic.squareParameter (k := k) (f i))
      (HAdic.squareParameter (k := k) x) := fun N ↦ by
  obtain ⟨s, hs⟩ := h N
  refine ⟨s, fun s' hs' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs s' hs'
  refine ⟨X ^ N * HAdic.squareParameter (k := k) y, ?_⟩
  rw [← map_sum, ← map_sub, hy, smul_eq_mul, map_mul, HAdic.squareParameter_X_pow, smul_eq_mul,
    ← mul_assoc, ← pow_add, two_mul]

omit [Algebra ℚ k] in
/-- The leg inverts the single leg. -/
theorem legSeries_oneLeg (u : PowerSeries (⨂[k] _ : Fin 1, Free I k)) :
    legSeries (k := k) 0 (oneLeg u) = u := by
  ext m
  simp only [oneLeg, legSeries, mapAlgHom_apply, coeff_map, RingHom.coe_coe]
  induction coeff m u using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, map_smul]
    congr 1
    simp only [tensorPowerLift, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      AlgHom.toLinearMap_apply, AlgHom.coe_id, id_eq, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply]
    exact congrArg _ (funext fun i ↦ by rw [Subsingleton.elim i 0, Pi.mulSingle_eq_same])
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The odd half of an element of `U_√ℏ`: the element `y` of `U_ℏ` with `x - √ℏ y` in `U_ℏ`. -/
def oddValue (a : I → I → ℤ) (d : I → kˣ) : RootPower a d 1 →+ FormalQuantumGroup a d where
  toFun := Quotient.lift (fun u ↦ mk a d (oneLeg (HAdic.oddPart u))) fun u v huv ↦ by
    refine mk_eq_mk_iff.2 ?_
    rw [← map_sub]
    exact oneLeg_mem ((rootMk_eq_iff_parts u v).1 (Quotient.sound huv)).2
  map_zero' := by
    change mk a d (oneLeg (HAdic.oddPart 0)) = 0
    rw [show HAdic.oddPart (0 : PowerSeries (⨂[k] _ : Fin 1, Free I k)) = 0 by
      ext; simp [HAdic.oddPart], map_zero, map_zero]
  map_add' := by
    rintro ⟨u⟩ ⟨v⟩
    change mk a d (oneLeg (HAdic.oddPart (u + v))) =
      mk a d (oneLeg (HAdic.oddPart u)) + mk a d (oneLeg (HAdic.oddPart v))
    rw [HAdic.oddPart_add, map_add, map_add]

/-- An element of `U_√ℏ` is the sum of its halves. -/
theorem rootLeg_evenValue_add (x : RootPower a d 1) :
    rootLeg a d 0 (evenValue a d x) + (X : PowerSeries k) • rootLeg a d 0 (oddValue a d x) = x := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  change rootLeg a d 0 (mk a d (oneLeg (HAdic.evenPart u))) +
    (X : PowerSeries k) • rootLeg a d 0 (mk a d (oneLeg (HAdic.oddPart u))) = _
  have h := X_pow_smul_rootMk (a := a) (d := d) 1
    (HAdic.squareParameter (k := k) (HAdic.oddPart u))
  rw [pow_one, pow_one] at h
  rw [rootLeg_mk, rootLeg_mk, legSeries_oneLeg, legSeries_oneLeg, h, ← map_add, HAdic.parts_add]

/-- The odd half of an element of `U_ℏ` is zero. -/
theorem oddValue_rootLeg (x : FormalQuantumGroup a d) : oddValue a d (rootLeg a d 0 x) = 0 := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  change mk a d
    (oneLeg (HAdic.oddPart (HAdic.squareParameter (k := k) (legSeries (k := k) 0 u)))) = _
  rw [HAdic.oddPart_squareParameter, map_zero, map_zero]

/-- Multiplying by `√ℏ` sends the even half to the odd one and `ℏ` times the odd half to the even
one. -/
theorem values_X_smul (y : RootPower a d 1) :
    evenValue a d ((X : PowerSeries k) • y) = (X : PowerSeries k) • oddValue a d y ∧
      oddValue a d ((X : PowerSeries k) • y) = evenValue a d y := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) y
  have h := X_pow_smul_rootMk (a := a) (d := d) 1 u
  rw [pow_one, pow_one] at h
  rw [h]
  constructor
  · change mk a d (oneLeg (HAdic.evenPart (X * u))) =
      (X : PowerSeries k) • mk a d (oneLeg (HAdic.oddPart u))
    rw [HAdic.evenPart_X_mul, ← pow_one (X : PowerSeries k), ← mk_X_pow_mul, pow_one,
      map_mul oneLeg]
    simp [oneLeg, mapAlgHom_apply]
  · change mk a d (oneLeg (HAdic.oddPart (X * u))) = mk a d (oneLeg (HAdic.evenPart u))
    rw [HAdic.oddPart_X_mul]

/-- The odd half is semilinear for the substitution `ℏ ↦ (√ℏ) ^ 2`. -/
theorem oddValue_squareParameter_smul (c : PowerSeries k) (y : RootPower a d 1) :
    oddValue a d (HAdic.squareParameter (k := k) c • y) = c • oddValue a d y := by
  conv_lhs => rw [← rootLeg_evenValue_add y, smul_add, smul_comm, ← rootLeg_smul, ← rootLeg_smul]
  rw [map_add, oddValue_rootLeg, (values_X_smul _).2, evenValue_rootLeg, zero_add]

/-- A `k⟦ℏ⟧`-linear map of `U_ℏ` extended to a `k⟦√ℏ⟧`-linear map of `U_√ℏ`. -/
def rootExtend (f : Module.End (PowerSeries k) (FormalQuantumGroup a d)) :
    Module.End (PowerSeries k) (RootPower a d 1) where
  toFun x := rootLeg a d 0 (f (evenValue a d x)) +
    (X : PowerSeries k) • rootLeg a d 0 (f (oddValue a d x))
  map_add' x y := by
    simp only [map_add, smul_add]
    abel
  map_smul' r x := by
    rw [RingHom.id_apply, ← HAdic.parts_add (k := k) r]
    simp only [add_smul, mul_smul, map_add, (values_X_smul _).1, (values_X_smul _).2,
      evenValue_squareParameter_smul, oddValue_squareParameter_smul, map_smul, rootLeg_smul,
      smul_add]
    rw [show HAdic.squareParameter (k := k) (X : PowerSeries k) = X * X by
      simpa [pow_two] using HAdic.squareParameter_X_pow (k := k) (A := k) 1]
    simp only [smul_smul, mul_assoc, mul_comm]
    abel

/-- The extension extends. -/
theorem rootExtend_rootLeg (f : Module.End (PowerSeries k) (FormalQuantumGroup a d))
    (x : FormalQuantumGroup a d) : rootExtend f (rootLeg a d 0 x) = rootLeg a d 0 (f x) := by
  simp [rootExtend, evenValue_rootLeg, oddValue_rootLeg]

end Canon.FormalQuantumGroup

end
