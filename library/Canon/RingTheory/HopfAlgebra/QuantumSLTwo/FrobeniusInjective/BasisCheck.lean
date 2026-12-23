import Canon.RingTheory.HopfAlgebra.QuantumSLTwo.FrobeniusInjective.Claims

namespace QuantumSLTwoBasisCheck

open QuantumSLTwo QuantumSLTwoBasis

/-- Over the zero ring the normal monomials are linearly independent (everything is). -/
theorem linearIndependent_punit (q : PUnitˣ) : LinearIndependentStatement PUnit q :=
  linearIndependent_of_subsingleton

/-- Over the zero ring the normal monomials span. -/
theorem span_punit (q : PUnitˣ) : SpanStatement PUnit q :=
  Subsingleton.elim _ _

/-- The basis statement holds over the zero ring. -/
theorem basis_punit : BasisStatement PUnit :=
  fun q => ⟨linearIndependent_punit q, span_punit q⟩

/-- The empty normal monomial is `1`. -/
theorem monomial_zero {k : Type*} [CommRing k] (q : kˣ) :
    monomial k q (.inl (0, 0, 0)) = 1 := by
  simp [monomial]

/-- Over `ℤ` the normal monomial `1` is not zero: the basis statement is not about a zero family. -/
theorem monomial_zero_ne_zero : monomial ℤ 1 (.inl (0, 0, 0)) ≠ 0 := by
  rw [monomial_zero]
  intro h
  have := congrArg (counitAlgHom (k := ℤ) (q := 1)) h
  simp at this

/-- The relation `ad = 1 + q⁻¹ bc` of `O_q[SL₂]`. -/
theorem rel_ad {k : Type*} [CommRing k] (q : kˣ) :
    (gen 0 0 * gen 1 1 : QuantumSLTwo k q) = 1 + ((q⁻¹ : kˣ) : k) • (gen 0 1 * gen 1 0) := by
  simpa only [map_mul, map_smul, map_add, map_one] using
    RingQuot.mkAlgHom_rel k (Rel.ad (k := k) (q := q))

/-- The word `ad` must be left out: over `ℤ` at `q = 1`, `ad`, `1` and `bc` are linearly
dependent, since `ad = 1 + bc`. -/
theorem not_linearIndependent_ad :
    ¬ LinearIndependent ℤ
      ![(gen 0 0 * gen 1 1 : QuantumSLTwo ℤ 1), 1, gen 0 1 * gen 1 0] := by
  have h : (gen 0 0 * gen 1 1 : QuantumSLTwo ℤ 1) =
      1 + (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) • (gen 0 1 * gen 1 0) := rel_ad 1
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨![1, -1, -1], ?_, 0, by simp⟩
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, h, inv_one, Units.val_one]
  module

/-- At `N = 1` the index map is the identity, hence injective. -/
theorem frobIndex_one : frobIndex 1 = id := by
  funext w
  rcases w with ⟨i, j, l⟩ | ⟨j, l, m⟩ <;> simp [frobIndex]

/-- The index statement at `N = 1`. -/
theorem frobIndex_injective_one : Function.Injective (frobIndex 1) := by
  rw [frobIndex_one]
  exact Function.injective_id

/-- `Frobenius k 1 1` is inhabited, by the identity. -/
def frobeniusId (k : Type*) [CommRing k] : Frobenius k 1 1 where
  toAlgHom := AlgHom.id k _
  map_gen _ _ := (pow_one _).symm

/-- Every `Frobenius k 1 1` is the identity: both agree on the generators. -/
theorem frobenius_one_eq_id {k : Type*} [CommRing k] (F : Frobenius k 1 1) :
    F.toAlgHom = AlgHom.id k _ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨i, j⟩
  exact (F.map_gen i j).trans ((frobeniusId k).map_gen i j).symm

/-- At `q = 1` the generators commute, hence `O_1[SL₂]` is commutative. -/
theorem commute_of_q_eq_one {k : Type*} [CommRing k] (x y : QuantumSLTwo k 1) :
    Commute x y := by
  have rel {x y : FreeAlgebra k (Fin 2 × Fin 2)} (h : Rel k 1 x y) :
      RingQuot.mkAlgHom k (Rel k 1) x = RingQuot.mkAlgHom k (Rel k 1) y :=
    RingQuot.mkAlgHom_rel k h
  have rba := rel Rel.ba; have rca := rel Rel.ca; have rdb := rel Rel.db
  have rdc := rel Rel.dc; have rcb := rel Rel.cb; have rad := rel Rel.ad
  have rda := rel Rel.da
  clear rel
  simp only [map_mul, map_add, map_one, Units.val_one, inv_one, one_smul] at *
  have hgen (i j l m : Fin 2) : Commute (gen i j : QuantumSLTwo k 1) (gen l m) := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
      first
      | exact Commute.refl _
      | exact rba | exact rba.symm | exact rca | exact rca.symm | exact rdb | exact rdb.symm
      | exact rdc | exact rdc.symm | exact rcb | exact rcb.symm
      | exact rad.trans rda.symm | exact rda.trans rad.symm
  have hg (i j : Fin 2) (y : QuantumSLTwo k 1) : Commute (gen i j) y := by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ y
    induction y using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
    | grade1 ij => exact hgen _ _ _ _
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
  | grade1 ij => exact hg _ _ y
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

/-- The monomial statement at `q = 1, N = 1`. -/
theorem frobeniusMonomial_one (k : Type*) [CommRing k] : FrobeniusMonomialStatement k 1 1 := by
  intro _ F w
  rw [frobenius_one_eq_id, frobIndex_one]
  rfl

/-- The injectivity statement at `q = 1, N = 1`. -/
theorem frobeniusInjective_one (k : Type*) [CommRing k] : FrobeniusInjectiveStatement k 1 1 := by
  intro _ F
  rw [frobenius_one_eq_id]
  exact Function.injective_id

/-- The centrality statement at `q = 1, N = 1`. -/
theorem frobeniusCentral_one (k : Type*) [CommRing k] : FrobeniusCentralStatement k 1 1 :=
  fun _ _ _ _ y => commute_of_q_eq_one _ y

#print axioms linearIndependent_punit
#print axioms span_punit
#print axioms basis_punit
#print axioms monomial_zero
#print axioms monomial_zero_ne_zero
#print axioms rel_ad
#print axioms not_linearIndependent_ad
#print axioms frobIndex_one
#print axioms frobIndex_injective_one
#print axioms frobenius_one_eq_id
#print axioms frobeniusMonomial_one
#print axioms frobeniusInjective_one
#print axioms commute_of_q_eq_one
#print axioms frobeniusCentral_one

end QuantumSLTwoBasisCheck
