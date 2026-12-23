import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Invariant
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.RibbonElement

/-!
# The tensor powers of the truncated quantum group and the completed tensor powers

The completed tensor power of `U_ℏ` modulo `ℏ ^ N` receives the tensor power of the truncation over
the truncated scalars, the legs going to the legs. The universal invariant of the bead calculus in
the truncation goes to the class of the universal invariant of `U_ℏ`.

## Main definitions

* `Canon.FormalQuantumGroup.TensorTrunc`: the completed tensor power modulo `ℏ ^ N`.
* `Canon.FormalQuantumGroup.truncPower`: the map from the tensor power of the truncation.

## Main statements

* `Canon.FormalQuantumGroup.truncPower_universalInvariant`: the two universal invariants.
* `Canon.FormalQuantumGroup.tensorToRoot_eq_of_forall`: elements that agree modulo every `ℏ ^ N`.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {n N : ℕ}

instance isScalarTower_tensorPower : IsScalarTower k (PowerSeries k) (TensorPower a d n) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k (TensorPower a d n) c =
      tensorMk a d (scalarSeries (algebraMap k (PowerSeries k) c))
    rw [← (tensorMk a d).commutes c]
    congr 1

/-- The completed tensor power of `U_ℏ` modulo `ℏ ^ N`. -/
abbrev TensorTrunc (a : I → I → ℤ) (d : I → kˣ) (n N : ℕ) : Type _ :=
  (TwoSidedIdeal.span {algebraMap (PowerSeries k) (TensorPower a d n)
    ((X : PowerSeries k) ^ N)}).ringCon.Quotient

/-- The class of an element of the completed tensor power modulo `ℏ ^ N`. -/
def tensorTruncMk (a : I → I → ℤ) (d : I → kˣ) (n N : ℕ) :
    TensorPower a d n →ₐ[PowerSeries k] TensorTrunc a d n N :=
  RingCon.mkₐ (PowerSeries k) _

theorem tensorTruncMk_surjective : Function.Surjective (tensorTruncMk a d n N) :=
  fun x ↦ Quotient.exists_rep x

theorem algebraMap_X_pow_tensorTrunc :
    algebraMap (PowerSeries k) (TensorTrunc a d n N) ((X : PowerSeries k) ^ N) = 0 := by
  rw [← (tensorTruncMk a d n N).commutes, ← map_zero (tensorTruncMk a d n N)]
  exact Quotient.sound' ((TwoSidedIdeal.rel_iff _ _ _).2
    (by rw [sub_zero]; exact TwoSidedIdeal.subset_span rfl))

instance : IsScalarTower k (PowerSeries k) (TensorTrunc a d n N) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [← (tensorTruncMk a d n N).commutes, ← IsScalarTower.algebraMap_apply]
    rfl

instance : Algebra (TruncScalar k N) (TensorTrunc a d n N) :=
  RingHom.toAlgebra'
    (Ideal.Quotient.lift _ (algebraMap (PowerSeries k) (TensorTrunc a d n N)) fun s hs ↦ by
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hs
      rw [map_mul, algebraMap_X_pow_tensorTrunc, zero_mul])
    fun r x ↦ by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact Algebra.commutes s x

instance : IsScalarTower k (TruncScalar k N) (TensorTrunc a d n N) :=
  ⟨fun c r x ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, rfl⟩ := tensorTruncMk_surjective x
    change algebraMap (PowerSeries k) (TensorTrunc a d n N) (c • s) * tensorTruncMk a d n N y =
      c • (algebraMap (PowerSeries k) (TensorTrunc a d n N) s * tensorTruncMk a d n N y)
    rw [← smul_mul_assoc]
    congr 1
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]⟩

theorem commute_tensorLeg_of_ne {i j : Fin n} (hij : i ≠ j) (x y : FormalQuantumGroup a d) :
    Commute (tensorLeg a d i x) (tensorLeg a d j y) := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  obtain ⟨v, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) y
  refine (HAdic.commute_of_coeff fun p q ↦ ?_).map (tensorMk a d)
  simpa [legSeries, mapAlgHom_apply] using commute_singleAlgHom (k := k) hij _ _

/-- The symbols in one leg of the completed tensor power modulo `ℏ ^ N`. -/
def truncPowerSym (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) (i : Fin n) :
    Free I k →ₐ[k] TensorTrunc a d n N :=
  (((tensorTruncMk a d n N).comp (tensorLeg a d i)).restrictScalars k).comp
    ((mk a d).comp (constSeries k _))

theorem truncEval_truncPowerSym (i : Fin n) (u : PowerSeries (Free I k)) :
    truncEval (N := N) (truncPowerSym a d N i) u =
      tensorTruncMk a d n N (tensorLeg a d i (mk a d u)) :=
  DFunLike.congr_fun (truncEval_ext (N := N) (ψ := truncEval (N := N) (truncPowerSym a d N i))
    (ψ' := (((tensorTruncMk a d n N).comp (tensorLeg a d i)).restrictScalars k).comp (mk a d))
    (truncEval_X _)
    (by
      have e : mk a d (X : PowerSeries (Free I k)) =
          algebraMap (PowerSeries k) (FormalQuantumGroup a d) X := by
        change mk a d X = mk a d (scalarSeries X)
        rw [scalarSeries, PowerSeries.map_X]
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, e, AlgHom.commutes]
      rfl)
    fun b ↦ truncEval_C _ b) u

/-- One leg of the completed tensor power modulo `ℏ ^ N`, as a map out of the truncation. -/
def truncPowerLeg (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) (i : Fin n) :
    Truncation a d N →ₐ[TruncScalar k N] TensorTrunc a d n N :=
  truncLift (truncPowerSym a d N i) fun r hr ↦ by
    rw [truncEval_truncPowerSym, show mk a d r = 0 from by
      rw [← map_zero (mk a d), mk_eq_mk_iff, sub_zero]
      exact HAdic.subset_closedSpan _ hr, map_zero, map_zero]

theorem truncPowerLeg_truncMk (i : Fin n) (u : PowerSeries (Free I k)) :
    truncPowerLeg a d N i (truncMk a d N u) = tensorTruncMk a d n N (tensorLeg a d i
      (mk a d u)) := by
  rw [truncPowerLeg, truncLift_truncMk, truncEval_truncPowerSym]

theorem commute_truncPowerLeg {i j : Fin n} (hij : i ≠ j) (x y : Truncation a d N) :
    Commute (truncPowerLeg a d N i x) (truncPowerLeg a d N j y) := by
  obtain ⟨u, rfl⟩ := truncMk_surjective x
  obtain ⟨v, rfl⟩ := truncMk_surjective y
  rw [truncPowerLeg_truncMk, truncPowerLeg_truncMk]
  exact (commute_tensorLeg_of_ne hij _ _).map _

/-- The tensor power of the truncation in the completed tensor power modulo `ℏ ^ N`. -/
def truncPower (a : I → I → ℤ) (d : I → kˣ) (n N : ℕ) :
    (⨂[TruncScalar k N] _ : Fin n, Truncation a d N) →ₐ[TruncScalar k N] TensorTrunc a d n N :=
  tensorPowerLift (truncPowerLeg a d N) fun _ _ hij x y ↦ commute_truncPowerLeg hij x y

theorem truncPower_inLeg (i : Fin n) (u : PowerSeries (Free I k)) :
    truncPower a d n N (LegMerge.inLeg i (truncMk a d N u)) =
      tensorTruncMk a d n N (tensorLeg a d i (mk a d u)) := by
  rw [truncPower, tensorPowerLift_single, truncPowerLeg_truncMk]

/-- Tensors of polynomials go to their classes. -/
theorem truncPower_mapPower (z : ⨂[k] _ : Fin n, Polynomial (Free I k)) :
    truncPower a d n N (BeadCalculus.mapPower (TruncScalar k N) (truncPoly a d N).toLinearMap n z) =
      tensorTruncMk a d n N (tensorMk a d (powerMap (polySeries (Free I k)) n z)) := by
  induction z using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r g =>
    simp only [map_smul, AlgHom.map_smul_of_tower, BeadCalculus.mapPower_tprod]
    congr 1
    simp only [truncPower, powerMap, tensorPowerLift, PiTensorProduct.liftAlgHom_apply,
      PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebraFin_apply, AlgHom.toLinearMap_apply, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    simp only [Function.comp_apply, AlgHom.comp_apply]
    exact truncPowerLeg_truncMk i _

/-- An element whose class vanishes is a multiple of `ℏ ^ N`. -/
theorem exists_smul_eq_of_tensorTruncMk_eq_zero {x : TensorPower a d n}
    (hx : tensorTruncMk a d n N x = 0) : ∃ y, x = (X : PowerSeries k) ^ N • y := by
  let J : TwoSidedIdeal (TensorPower a d n) :=
    .mk' {u | ∃ y, u = (X : PowerSeries k) ^ N • y}
      ⟨0, by rw [smul_zero]⟩
      (fun {u v} hu hv ↦ by
        obtain ⟨y, rfl⟩ := hu; obtain ⟨z, rfl⟩ := hv
        exact ⟨y + z, by rw [smul_add]⟩)
      (fun {u} hu ↦ by
        obtain ⟨y, rfl⟩ := hu
        exact ⟨-y, by rw [smul_neg]⟩)
      (fun {u v} hv ↦ by
        obtain ⟨y, rfl⟩ := hv
        exact ⟨u * y, by rw [mul_smul_comm]⟩)
      (fun {u v} hu ↦ by
        obtain ⟨y, rfl⟩ := hu
        exact ⟨y * v, by rw [smul_mul_assoc]⟩)
  have hm := (TwoSidedIdeal.rel_iff _ _ _).1
    (Quotient.exact' (hx.trans (map_zero (tensorTruncMk a d n N)).symm))
  rw [sub_zero] at hm
  have hJ : TwoSidedIdeal.span {algebraMap (PowerSeries k) (TensorPower a d n) (X ^ N)} ≤ J := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ rfl
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    exact ⟨1, by rw [Algebra.smul_def, mul_one]⟩
  have := hJ hm
  rwa [TwoSidedIdeal.mem_mk'] at this

/-- Elements of the completed tensor power that agree modulo every `ℏ ^ N` agree in the powers
of `U_√ℏ`. -/
theorem tensorToRoot_eq_of_forall {x y : TensorPower a d n}
    (h : ∀ N, tensorTruncMk a d n N x = tensorTruncMk a d n N y) :
    tensorToRoot a d n x = tensorToRoot a d n y := by
  refine sub_eq_zero.1 (rootPower_eq_zero _ fun N ↦ ?_)
  obtain ⟨z, hz⟩ := exists_smul_eq_of_tensorTruncMk_eq_zero (N := N) (x := x - y)
    (by rw [map_sub, h N, sub_self])
  refine ⟨(X : PowerSeries k) ^ N • tensorToRoot a d n z, ?_⟩
  rw [← map_sub, hz, tensorToRoot_smul, HAdic.squareParameter_X_pow, smul_smul, ← pow_add, two_mul]

section Invariant

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} [IsSymmetrisedCartan D.a d]
  (h : IsStandardData D d w)

/-- The universal invariant of the truncation goes to the class of that of `U_ℏ`. -/
theorem truncPower_universalInvariant (T : BottomTangleDiagram n) :
    truncPower D.a d n N
        (Canon.universalInvariant (isRibbonElement_truncRibbon (N := N) h) T) =
      tensorTruncMk D.a d n N (tensorMk D.a d (universalInvariantSeries D d w h T)) := by
  set hv := isRibbonElement_truncRibbon (N := N) h
  have hG := balancedElement_truncRibbon (N := N) h
  set W := BeadCalculus.decorate (legTrunc d N) (crossingTrunc D d w h N) (cupTrunc D d w N)
    (capTrunc D d w N) T.diagram with hW
  set e := (Equiv.ofBijective _ T.bijective_component).symm with he
  have hcongr : tensorTruncMk D.a d n N (tensorMk D.a d (universalInvariantSeries D d w h T)) =
      tensorTruncMk D.a d n N (tensorMk D.a d (truncValue d D h N T)) := by
    obtain ⟨u, hu⟩ := (X_pow_dvd_iff (n := N)
      (φ := universalInvariantSeries D d w h T - truncValue d D h N T)).2 fun m hm ↦ by
        rw [map_sub, coeff_universalInvariantSeries d D h T hm, sub_self]
    have hX : tensorTruncMk D.a d n N (tensorMk D.a d (X ^ N)) = 0 := by
      rw [← algebraMap_X_pow_tensorTrunc (a := D.a) (d := d) (n := n) (N := N),
        ← (tensorTruncMk D.a d n N).commutes]
      refine congrArg (tensorTruncMk D.a d n N) ?_
      change _ = tensorMk D.a d (scalarSeries ((X : PowerSeries k) ^ N))
      simp [scalarSeries]
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hu, map_mul, map_mul, hX, zero_mul]
  have hinv : Canon.universalInvariant hv T =
      BeadCalculus.mapPower (TruncScalar k N) (truncPoly D.a d N).toLinearMap n
        (PiTensorProduct.reindex k
          (fun _ : Fin T.diagram.strandTrace.numPieces ↦ Polynomial (Free I k)) e
          (PiTensorProduct.map (fun _ ↦ BeadCalculus.readFrom 0) W)) := by
    rw [Canon.universalInvariant, BeadCalculus.wordTensor, ← BeadCalculus.mapPower_decorate
      (cr := crossingTrunc D d w h N) (cup := cupTrunc D d w N) (cap := capTrunc D d w N)
      (φ := (truncPoly D.a d N).toLinearMap) legBead_truncPoly
      (crossingElement_truncation h hv) (cupBead_truncation h hv hG)
      (capBead_truncation h hv hG), ← hW, ← he]
    induction W using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul_tprod r g =>
      simp only [map_smul, LinearMap.map_smul_of_tower]
      congr 1
      simp only [BeadCalculus.mapPower_tprod, PiTensorProduct.map_tprod,
        AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
        BeadCalculus.readFrom_mapWord]
  rw [hinv, truncPower_mapPower, hcongr]
  rfl

end Invariant

end Canon.FormalQuantumGroup

end
