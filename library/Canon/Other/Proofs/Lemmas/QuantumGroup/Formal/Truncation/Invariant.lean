import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootCoordinates
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.DecorateMap

/-!
# The universal invariant in the truncated quantum group

A functional on `U_ℏ` over the series gives one on `U_ℏ / ℏ ^ N`. For a ribbon element of
`U_ℏ / ℏ ^ N` with balanced element `K_{-2ρ}` the product of such functionals at the universal
invariant of the bead calculus is the class of the value of their product on the completed tensor
power at the universal invariant of `U_ℏ`.

## Main definitions

* `Canon.FormalQuantumGroup.truncFunctional`: the functional on the truncation.

## Main statements

* `Canon.FormalQuantumGroup.exists_value_universalInvariant_truncation`: the two values agree.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {N : ℕ}

section Functional

/-- The functional on the truncation induced by a functional on `U_ℏ`. -/
def truncFunctional (f : FormalQuantumGroup a d →ₗ[PowerSeries k] PowerSeries k) :
    Truncation a d N →ₗ[TruncScalar k N] TruncScalar k N where
  toFun := Quotient.lift (fun u ↦ Ideal.Quotient.mk _ (f (mk a d u))) fun u v h ↦ by
    obtain ⟨y, hy⟩ := exists_smul_eq_of_mem_truncIdeal ((TwoSidedIdeal.rel_iff _ _ _).1 h)
    rw [Ideal.Quotient.eq, ← map_sub, ← map_sub, hy, map_smul, smul_eq_mul]
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  map_add' := by
    rintro ⟨u⟩ ⟨v⟩
    change Ideal.Quotient.mk _ (f (mk a d (u + v))) = _
    rw [map_add, map_add, map_add]
  map_smul' r := by
    rintro ⟨u⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk _ (f (mk a d (scalarSeries s * u))) =
      Ideal.Quotient.mk _ s * Ideal.Quotient.mk _ (f (mk a d u))
    rw [map_mul (FormalQuantumGroup.mk a d),
      show FormalQuantumGroup.mk a d (scalarSeries s) = algebraMap (PowerSeries k) _ s from rfl,
      ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul]

@[simp]
theorem truncFunctional_truncMk (f : FormalQuantumGroup a d →ₗ[PowerSeries k] PowerSeries k)
    (u : PowerSeries (Free I k)) :
    truncFunctional (N := N) f (truncMk a d N u) = Ideal.Quotient.mk _ (f (mk a d u)) := rfl

end Functional

section Beads

/-- Series agreeing below `ℏ ^ N` have the same class in the truncation. -/
theorem truncMk_eq_of_coeff_eq {u v : PowerSeries (Free I k)}
    (h : ∀ m < N, coeff m u = coeff m v) : truncMk a d N u = truncMk a d N v :=
  truncMk_eq_iff.2 (mem_of_coeff_eq (TwoSidedIdeal.subset_span (Or.inr rfl)) h)

variable (a d N) in
/-- The class of a polynomial over the symbols. -/
def truncPoly : Polynomial (Free I k) →ₐ[k] Truncation a d N :=
  (truncMk a d N).comp (polySeries (Free I k))

theorem truncPoly_monomial (m : ℕ) (x : Free I k) :
    truncPoly a d N (Polynomial.monomial m x) =
      algebraMap (TruncScalar k N) (Truncation a d N) (truncParam k N) ^ m *
        truncSym a d N x := by
  change truncMk a d N ((Polynomial.monomial m x : Polynomial (Free I k)) :
    PowerSeries (Free I k)) = _
  rw [Polynomial.coe_monomial, monomial_eq_C_mul_X_pow, (commute_X_pow _ _).eq, map_mul, map_pow,
    truncMk_X]
  rfl

theorem truncPoly_trunc (u : PowerSeries (Free I k)) :
    truncPoly a d N (trunc N u) = truncMk a d N u :=
  truncMk_eq_of_coeff_eq fun m hm ↦ by simp [polySeries, coeff_trunc, hm]

/-- Pairs of truncations have the classes of the series. -/
theorem mapSquare_pairTrunc (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    BeadCalculus.mapSquare (TruncScalar k N) (truncPoly a d N).toLinearMap (pairTrunc N u) =
      truncSquare a d N u := by
  rw [pairTrunc, map_sum]
  change _ = ∑ m ∈ Finset.range N,
    algebraMap (TruncScalar k N) (Truncation a d N ⊗[TruncScalar k N] Truncation a d N)
      (truncParam k N) ^ m * truncSquareSym a d N (coeff m u)
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  induction coeff m u using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | smul_tprod r g =>
    simp only [map_smul, mul_smul_comm]
    congr 1
    rw [pairFactors_tprod, TensorProduct.map_tmul, BeadCalculus.mapSquare_tmul,
      truncSquareSym]
    simp only [tensorPowerLift, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
      AlgHom.toLinearMap_apply, LinearMap.restrictScalars_apply, truncPoly_monomial,
      pow_zero, one_mul, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rw [← map_pow, ← map_pow, Algebra.TensorProduct.algebraMap_apply]
    change _ = (algebraMap (TruncScalar k N) (Truncation a d N) (truncParam k N ^ m) ⊗ₜ 1) *
      ((truncSym a d N (g 0) ⊗ₜ 1) * (1 ⊗ₜ truncSym a d N (g 1)))
    simp

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I}
  [IsSymmetrisedCartan D.a d]

omit [Fintype I] [DecidableEq I] in
/-- The beads of the legs go to those of the truncation. -/
theorem legBead_truncPoly (b : Bool) (z : Polynomial (Free I k)) :
    BeadCalculus.legBead (TruncScalar k N) b (truncPoly D.a d N z) =
      BeadCalculus.mapWord (TruncScalar k N) (truncPoly D.a d N).toLinearMap
        (legTrunc d N b z) := by
  cases b
  · simp [BeadCalculus.legBead, legTrunc]
  · simp only [BeadCalculus.legBead, legTrunc, if_true, LinearMap.comp_apply,
      BeadCalculus.mapWord_ι, AlgHom.toLinearMap_apply]
    congr 1
    change HopfAlgebra.antipode (TruncScalar k N) (truncMk D.a d N (z : PowerSeries (Free I k))) =
      truncMk D.a d N (antipodeTrunc d N z : PowerSeries (Free I k))
    rw [antipode_truncMk]
    exact truncMk_eq_of_coeff_eq fun m hm ↦ (coeff_antipodeTrunc d z hm).symm

variable (h : IsStandardData D d w) {v : Truncation D.a d N}
  (hv : IsRibbonElement (truncR N h) v) (hG : balancedElement hv = truncBalanced D d w N 1)

/-- The crossing elements go to those of the truncation. -/
theorem crossingElement_truncation (o : Bool) :
    BeadCalculus.crossingElement hv o =
      BeadCalculus.mapSquare (TruncScalar k N) (truncPoly D.a d N).toLinearMap
        (crossingTrunc D d w h N o) := by
  rw [crossingTrunc, mapSquare_pairTrunc]
  cases o
  · exact Units.inv_eq_of_mul_eq_one_right (by
      rw [IsUnit.unit_spec]
      exact (truncRInv_mul_truncR N h).2)
  · rfl

include hG in
/-- The beads of the minima go to those of the truncation. -/
theorem cupBead_truncation (a : TangleEnd Unit) :
    BeadCalculus.cupBead hv a =
      BeadCalculus.mapWord (TruncScalar k N) (truncPoly D.a d N).toLinearMap
        (cupTrunc D d w N a) := by
  obtain ⟨_, b⟩ := a
  cases b
  · simp [BeadCalculus.cupBead, cupTrunc, hG, truncPoly_trunc, truncBalanced]
  · simp [BeadCalculus.cupBead, cupTrunc]

include hG in
/-- The beads of the maxima go to those of the truncation. -/
theorem capBead_truncation (a : TangleEnd Unit) :
    BeadCalculus.capBead hv a =
      BeadCalculus.mapWord (TruncScalar k N) (truncPoly D.a d N).toLinearMap
        (capTrunc D d w N a) := by
  obtain ⟨_, b⟩ := a
  cases b
  · simp [BeadCalculus.capBead, capTrunc]
  · simp only [BeadCalculus.capBead, capTrunc, if_true, BeadCalculus.mapWord_ι, hG,
      antipode_truncBalanced, AlgHom.toLinearMap_apply, truncPoly_trunc]
    rfl

end Beads

section Value

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I}
  [IsSymmetrisedCartan D.a d] (h : IsStandardData D d w) {v : Truncation D.a d N}
  (hv : IsRibbonElement (truncR N h) v) (hG : balancedElement hv = truncBalanced D d w N 1)

include hG in
/-- **The values in the truncation.** A product of functionals on the completed tensor power at
the universal invariant is, modulo the parameter to the `2 N`, the square substitution of a series
whose class is the product of the functionals on the truncation at the universal invariant of its
bead calculus. -/
theorem exists_value_universalInvariant_truncation {n : ℕ} (T : BottomTangleDiagram n)
    (f : Fin n → (FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k))
    {Φ : RootPower D.a d n →ₗ[PowerSeries k] PowerSeries k}
    (hΦ : ∀ u : Fin n → FormalQuantumGroup D.a d,
      Φ (List.ofFn fun i ↦ rootLeg D.a d i (u i)).prod =
        HAdic.squareParameter (k := k) (List.ofFn fun i ↦ f i (u i)).prod) :
    ∃ p : PowerSeries k,
      X ^ (2 * N) ∣ Φ (rootUniversalInvariant D d w h T) - HAdic.squareParameter (k := k) p ∧
      Ideal.Quotient.mk _ p = PiTensorProduct.lift
        ((MultilinearMap.mkPiAlgebra (TruncScalar k N) (Fin n) (TruncScalar k N)).compLinearMap
          fun i ↦ truncFunctional (f i))
        (Canon.universalInvariant hv T) := by
  set W := BeadCalculus.decorate (legTrunc d N) (crossingTrunc D d w h N) (cupTrunc D d w N)
    (capTrunc D d w N) T.diagram with hW
  set e := (Equiv.ofBijective _ T.bijective_component).symm with he
  set x := PiTensorProduct.reindex k (fun _ : Fin T.diagram.strandTrace.numPieces ↦
    Polynomial (Free I k)) e (PiTensorProduct.map (fun _ ↦ BeadCalculus.readFrom 0) W)
  let L : (⨂[k] _ : Fin n, Polynomial (Free I k)) →ₗ[k] PowerSeries k :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) (PowerSeries k)).compLinearMap
      fun i ↦ (f i).restrictScalars k ∘ₗ ((mk D.a d).comp (polySeries (Free I k))).toLinearMap)
  refine ⟨L x, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := mem_powerMultiples.1 (rootMk_squareParameter_sub_mem (K := N)
      (a := D.a) (d := d) fun m hm ↦ coeff_universalInvariantSeries d D h T hm)
    have hx : ∀ z : ⨂[k] _ : Fin n, Polynomial (Free I k),
        Φ (rootTensorValue D.a d n z) = HAdic.squareParameter (k := k) (L z) := fun z ↦ by
      induction z using PiTensorProduct.induction_on with
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | smul_tprod r g =>
        rw [AlgHom.map_smul_of_tower, LinearMap.map_smul_of_tower, map_smul, map_smul]
        congr 1
        have hg : PiTensorProduct.tprod k g =
            (List.ofFn fun i ↦ Canon.LegMerge.inLeg (k := k) i (g i)).prod := by
          conv_lhs => rw [← show (List.ofFn fun i ↦
              (Pi.mulSingle i (g i) : Fin n → Polynomial (Free I k))).prod =
                g from funext fun j ↦ by
            rw [Pi.list_prod_apply, List.map_ofFn]
            have : ((fun q : Fin n → Polynomial (Free I k) ↦ q j) ∘
                fun i ↦ Pi.mulSingle i (g i)) = Pi.mulSingle j (g j) := funext fun i ↦ by
              rcases eq_or_ne i j with rfl | h <;> simp [*, Ne.symm]
            rw [this, FiniteType.EnvelopingPower.prod_ofFn_mulSingle],
            ← PiTensorProduct.tprodMonoidHom_apply, map_list_prod, List.map_ofFn]
          rfl
        rw [show L (PiTensorProduct.tprod k g) =
          (List.ofFn fun i ↦ f i (mk D.a d (g i : PowerSeries (Free I k)))).prod by
            simp [L, List.prod_ofFn, polySeries], ← hΦ, hg, map_list_prod, List.map_ofFn]
        congr 3
        funext i
        exact rootTensorValue_inLeg i (g i)
    refine ⟨Φ y, ?_⟩
    rw [← hx x, ← map_sub, ← smul_eq_mul, ← map_smul, hy]
    rfl
  · have hread : ∀ (m : ℕ) (z : ⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))),
        PiTensorProduct.map (fun _ ↦ BeadCalculus.readFrom (k := TruncScalar k N) 0)
          (BeadCalculus.mapPower (TruncScalar k N)
            (BeadCalculus.mapWord (TruncScalar k N) (truncPoly D.a d N).toLinearMap).toLinearMap
            m z) =
        BeadCalculus.mapPower (TruncScalar k N) (truncPoly D.a d N).toLinearMap m
          (PiTensorProduct.map (fun _ ↦ BeadCalculus.readFrom (k := k) 0) z) := fun m z ↦ by
      induction z using PiTensorProduct.induction_on with
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | smul_tprod r g =>
        simp only [map_smul, LinearMap.map_smul_of_tower, BeadCalculus.mapPower_tprod,
          PiTensorProduct.map_tprod, AlgHom.toLinearMap_apply,
          BeadCalculus.readFrom_mapWord]
    have hlift : ∀ z : ⨂[k] _ : Fin T.diagram.strandTrace.numPieces, Polynomial (Free I k),
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (TruncScalar k N) (Fin n)
            (TruncScalar k N)).compLinearMap fun i ↦ truncFunctional (f i))
          (PiTensorProduct.reindex (TruncScalar k N) (fun _ ↦ Truncation D.a d N) e
            (BeadCalculus.mapPower (TruncScalar k N) (truncPoly D.a d N).toLinearMap _ z)) =
        Ideal.Quotient.mk _ (L (PiTensorProduct.reindex k _ e z)) := fun z ↦ by
      induction z using PiTensorProduct.induction_on with
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | smul_tprod r g =>
        simp only [map_smul, ← Ideal.Quotient.mkₐ_eq_mk k]
        rw [← algebraMap_smul (TruncScalar k N) r, map_smul, map_smul, algebraMap_smul]
        congr 1
        simp [L, truncPoly, polySeries]
    rw [← hlift, ← hread, hW, BeadCalculus.mapPower_decorate
      (leg' := BeadCalculus.legBead (TruncScalar k N)) (cr' := BeadCalculus.crossingElement hv)
      (cup' := BeadCalculus.cupBead hv) (cap' := BeadCalculus.capBead hv) legBead_truncPoly
      (crossingElement_truncation h hv) (cupBead_truncation h hv hG) (capBead_truncation h hv hG)]
    rfl

end Value

end Canon.FormalQuantumGroup

end
