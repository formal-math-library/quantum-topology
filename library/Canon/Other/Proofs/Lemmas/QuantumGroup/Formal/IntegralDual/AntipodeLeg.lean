import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspInvariance
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TensorExponential

/-!
# The antipode in the first leg of the completed square

For standard data `S ⊗ id` descends to the completed square of `U_ℏ`. It sends a product with
factors in the legs to a sandwich, so an expansion of `(S ⊗ id) v` as a sum of sandwiches of
`(S ⊗ id) v'` gives one of `(S ⊗ id) (z v)` by those of `(S ⊗ id) (z v')`.

## Main definitions

* `Canon.FormalQuantumGroup.IsStandardData.antipodeLeg`: the map.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.hasAdicSum_antipodeLeg_mul`: expansions multiply.
* `Canon.FormalQuantumGroup.IsStandardData.claspElement_eq`: the clasp element as a value.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}
  {w : List I}

/-- `S ⊗ id` on the completed square of `U_ℏ`. -/
def IsStandardData.antipodeLeg (h : IsStandardData D d w) :
    TensorPower D.a d 2 →ₗ[PowerSeries k] TensorPower D.a d 2 where
  toFun := Quotient.lift (fun u ↦ tensorMk D.a d (antipodeFirst d u)) fun u v huv ↦ by
    refine tensorMk_eq_tensorMk_iff.2 ?_
    have hm := cubeLeft_mem d h.symmetric (fun _ _ hij ↦ D.a_nonpos hij)
      (mapAlgHom_placeLegs_mem (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3)
        ((TwoSidedIdeal.rel_iff _ _ _).1 huv)) 1
    change (cubeLeft d _ (HAdic.leg13 (_ - _))).unop 1 ∈ _ at hm
    rw [map_sub, map_sub, unop_sub, LinearMap.sub_apply] at hm
    exact hm
  map_add' := by
    rintro ⟨u⟩ ⟨v⟩
    change tensorMk D.a d (antipodeFirst d (u + v)) =
      tensorMk D.a d (antipodeFirst d u) + tensorMk D.a d (antipodeFirst d v)
    rw [← antipodeFirstMap_apply, ← antipodeFirstMap_apply, ← antipodeFirstMap_apply, map_add,
      map_add]
  map_smul' r := by
    rintro ⟨u⟩
    change tensorMk D.a d (antipodeFirst d (scalarSeries r * u)) =
      algebraMap (PowerSeries k) (TensorPower D.a d 2) r * tensorMk D.a d (antipodeFirst d u)
    rw [show scalarSeries (A := ⨂[k] _ : Fin 2, Free I k) r =
      legSeries 0 (scalarSeries r) * legSeries 1 1 by
        rw [map_one, mul_one, legSeries, mapAlgHom_scalarSeries], antipodeFirst_legs_mul,
      map_one, one_mul, map_mul, ← tensorLeg_mk]
    change _ * tensorLeg D.a d 0 (h.antipode (algebraMap _ _ r)).unop = _
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, unop_op, AlgHom.commutes,
      ← Algebra.commutes]

namespace IsStandardData

variable (h : IsStandardData D d w)

/-- The class of a series goes to that of its `S ⊗ id`. -/
theorem antipodeLeg_mk (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    h.antipodeLeg (tensorMk D.a d u) = tensorMk D.a d (antipodeFirst d u) :=
  rfl

/-- `S ⊗ id` fixes the unit. -/
theorem antipodeLeg_one : h.antipodeLeg 1 = 1 := by
  rw [← map_one (tensorMk (n := 2) D.a d), h.antipodeLeg_mk, antipodeFirst_one]

/-- A product with legs on the left. -/
theorem antipodeLeg_legs_mul (p q : FormalQuantumGroup D.a d) (z : TensorPower D.a d 2) :
    h.antipodeLeg (tensorLeg D.a d 0 p * tensorLeg D.a d 1 q * z) =
      tensorLeg D.a d 1 q * h.antipodeLeg z * tensorLeg D.a d 0 (h.antipode p).unop := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) p
  obtain ⟨v, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) q
  obtain ⟨x, rfl⟩ := tensorMk_surjective (a := D.a) (d := d) z
  change h.antipodeLeg (tensorMk D.a d (legSeries 0 u) * tensorMk D.a d (legSeries 1 v) *
    tensorMk D.a d x) = _
  rw [← map_mul, ← map_mul, h.antipodeLeg_mk, antipodeFirst_legs_mul, map_mul, map_mul]
  rfl

/-- A product with legs on the right. -/
theorem antipodeLeg_mul_legs (p q : FormalQuantumGroup D.a d) (z : TensorPower D.a d 2) :
    h.antipodeLeg (z * (tensorLeg D.a d 0 p * tensorLeg D.a d 1 q)) =
      tensorLeg D.a d 0 (h.antipode p).unop * h.antipodeLeg z * tensorLeg D.a d 1 q := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) p
  obtain ⟨v, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) q
  obtain ⟨x, rfl⟩ := tensorMk_surjective (a := D.a) (d := d) z
  change h.antipodeLeg (tensorMk D.a d x *
    (tensorMk D.a d (legSeries 0 u) * tensorMk D.a d (legSeries 1 v))) = _
  rw [← map_mul, ← map_mul, h.antipodeLeg_mk, antipodeFirst_mul_legs, map_mul, map_mul]
  rfl

end IsStandardData

/-- A linear map of the completed square that is divisible by `ℏ ^ N` on products over the legs is
divisible by it everywhere. -/
theorem exists_eq_X_pow_smul_of_legs {a : I → I → ℤ} {N : ℕ}
    (G : TensorPower a d 2 →ₗ[PowerSeries k] TensorPower a d 2)
    (hG : ∀ x y, ∃ e, G (tensorLeg a d 0 x * tensorLeg a d 1 y) = (X : PowerSeries k) ^ N • e)
    (z : TensorPower a d 2) : ∃ e, G z = (X : PowerSeries k) ^ N • e := by
  set P : Submodule (PowerSeries k) (TensorPower a d 2) :=
    LinearMap.range (LinearMap.lsmul (PowerSeries k) (TensorPower a d 2) (X ^ N)) with hP
  have hsep : ∀ q : TensorPower a d 2 ⧸ P,
      (∀ M : ℕ, ∃ y, q = (X : PowerSeries k) ^ M • y) → q = 0 := fun q hq ↦ by
    obtain ⟨y, rfl⟩ := hq N
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨y, rfl⟩
  have e : P.mkQ ∘ₗ G = 0 := squareLinearMap_ext hsep fun x y ↦ by
    obtain ⟨e, he⟩ := hG x y
    rw [LinearMap.comp_apply, he, LinearMap.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨e, rfl⟩
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero P).1 (LinearMap.congr_fun e z)
  exact ⟨y, hy.symm⟩

namespace IsStandardData

variable (h : IsStandardData D d w)

/-- If `(S ⊗ id) v` is a sum of sandwiches `(a_i ⊗ 1) (S ⊗ id) v' (1 ⊗ b_i)`, then
`(S ⊗ id) (z v)` is that of the sandwiches of `(S ⊗ id) (z v')`. -/
theorem hasAdicSum_antipodeLeg_mul {ι : Type*} {a b : ι → FormalQuantumGroup D.a d}
    {v v' : TensorPower D.a d 2}
    (hv : HasAdicSum (X : PowerSeries k)
      (fun i ↦ tensorLeg D.a d 0 (a i) * h.antipodeLeg v' * tensorLeg D.a d 1 (b i))
      (h.antipodeLeg v))
    (z : TensorPower D.a d 2) :
    HasAdicSum (X : PowerSeries k)
      (fun i ↦ tensorLeg D.a d 0 (a i) * h.antipodeLeg (z * v') * tensorLeg D.a d 1 (b i))
      (h.antipodeLeg (z * v)) := fun N ↦ by
  obtain ⟨s, hs⟩ := hv N
  refine ⟨s, fun s' hs' ↦ ?_⟩
  obtain ⟨e, he⟩ := hs s' hs'
  refine exists_eq_X_pow_smul_of_legs
    (h.antipodeLeg ∘ₗ LinearMap.mulRight (PowerSeries k) v -
      ∑ i ∈ s', LinearMap.mulRight (PowerSeries k) (tensorLeg D.a d 1 (b i)) ∘ₗ
        LinearMap.mulLeft (PowerSeries k) (tensorLeg D.a d 0 (a i)) ∘ₗ
          h.antipodeLeg ∘ₗ LinearMap.mulRight (PowerSeries k) v') (fun x y ↦ ?_) z |>.imp
    fun e' he' ↦ by simpa using he'
  refine ⟨tensorLeg D.a d 1 y * e * tensorLeg D.a d 0 (h.antipode x).unop, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h.antipodeLeg_legs_mul]
  rw [← smul_mul_assoc, ← mul_smul_comm, ← he, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← mul_assoc]
  rw [(commute_tensorLeg (a i) y).eq, mul_assoc _ _ (tensorLeg D.a d 1 (b i)),
    (commute_tensorLeg (h.antipode x).unop (b i)).eq, ← mul_assoc]

/-- If `(S ⊗ id) v` is a sum of sandwiches `(1 ⊗ a_i) (S ⊗ id) v' (b_i ⊗ 1)`, then
`(S ⊗ id) (v z)` is that of the sandwiches of `(S ⊗ id) (v' z)`. -/
theorem hasAdicSum_antipodeLeg_mul' {ι : Type*} {a b : ι → FormalQuantumGroup D.a d}
    {v v' : TensorPower D.a d 2}
    (hv : HasAdicSum (X : PowerSeries k)
      (fun i ↦ tensorLeg D.a d 1 (a i) * h.antipodeLeg v' * tensorLeg D.a d 0 (b i))
      (h.antipodeLeg v))
    (z : TensorPower D.a d 2) :
    HasAdicSum (X : PowerSeries k)
      (fun i ↦ tensorLeg D.a d 1 (a i) * h.antipodeLeg (v' * z) * tensorLeg D.a d 0 (b i))
      (h.antipodeLeg (v * z)) := fun N ↦ by
  obtain ⟨s, hs⟩ := hv N
  refine ⟨s, fun s' hs' ↦ ?_⟩
  obtain ⟨e, he⟩ := hs s' hs'
  refine exists_eq_X_pow_smul_of_legs
    (h.antipodeLeg ∘ₗ LinearMap.mulLeft (PowerSeries k) v -
      ∑ i ∈ s', LinearMap.mulRight (PowerSeries k) (tensorLeg D.a d 0 (b i)) ∘ₗ
        LinearMap.mulLeft (PowerSeries k) (tensorLeg D.a d 1 (a i)) ∘ₗ
          h.antipodeLeg ∘ₗ LinearMap.mulLeft (PowerSeries k) v') (fun x y ↦ ?_) z |>.imp
    fun e' he' ↦ by simpa using he'
  refine ⟨tensorLeg D.a d 0 (h.antipode x).unop * e * tensorLeg D.a d 1 y, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h.antipodeLeg_mul_legs]
  rw [← smul_mul_assoc, ← mul_smul_comm, ← he, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← mul_assoc]
  rw [← (commute_tensorLeg (h.antipode x).unop (a i)).eq, mul_assoc _ _ (tensorLeg D.a d 0 (b i)),
    ← (commute_tensorLeg (b i) y).eq, ← mul_assoc]

/-- The clasp element is the value of `S ⊗ id` at the monodromy. -/
theorem claspElement_eq [Fintype I] [DecidableEq I] :
    h.claspElement = h.antipodeLeg
      (tensorMk D.a d (HAdic.flip (rMatrixSeries D d w h)) *
        tensorMk D.a d (rMatrixSeries D d w h)) := by
  rw [← map_mul, h.antipodeLeg_mk]
  rfl

end IsStandardData

end Canon.FormalQuantumGroup

end
