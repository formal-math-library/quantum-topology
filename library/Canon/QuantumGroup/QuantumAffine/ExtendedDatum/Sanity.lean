/-
Tests of the extended Cartan matrix and of the null root.
-/
import Canon.Lemmas.FurtherNotions.DrinfeldBeck.Affine
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.QuantumRatio
import Canon.Published3.Coxeter.NullVector
import Canon.QuantumGroup.QuantumAffine.ExtendedDatum

/-!
# Tests of `Canon.QuantumGroup.QuantumAffine.ExtendedDatum`

* The extended datum restricts to the datum `C` on the nodes `I`; the null root is a null vector of
  its matrix, and it is the only extension of `C` with this property.
* Its form is positive semidefinite, with the multiples of the null root as its null vectors: so it
  is of affine type, and not of finite type.
* The coefficients of the null root are positive, and that of the node `0` is `1`.
* The positive affine roots are sums of simple ones.
* The matrices, symmetrizers and null roots of the types `A₁`, `A₂`, `B₂` and `G₂`.
-/

namespace ComparisonTheorems.DrinfeldJimbo.ExtendedSanity

open QuantumGroup CartanDatum

variable {I : Type} [Fintype I] {C : CartanDatum I}

/-- The coefficients of the null root. -/
theorem nullRoot_apply :
    nullRoot C none = 1 ∧ ∀ i, nullRoot C (some i) = C.highestRoot i := by
  constructor
  · simp [nullRoot]
  · intro i
    classical
    simp [nullRoot, Finsupp.single_apply]

/-- The null root is the vector of the Kac labels. -/
theorem nullRoot_eq_sum :
    nullRoot C = ∑ p, FurtherNotions.kacLabel C p • Finsupp.single p 1 := by
  refine Finsupp.ext fun p => ?_
  rw [FurtherNotions.sum_kacLabel_apply]
  cases p with
  | none => simpa [FurtherNotions.kacLabel] using nullRoot_apply.1
  | some i => rw [nullRoot_apply.2, FurtherNotions.coe_kacLabel_some]

variable [DecidableEq I] (hC : C.IsSimple)

omit [DecidableEq I] in
/-- The extended datum extends the datum of the Lie algebra. -/
theorem extendedDatum_some (i j : I) :
    (extendedDatum hC).cartan (some i) (some j) = C.cartan i j ∧
      (extendedDatum hC).d (some i) = C.d i :=
  ⟨rfl, rfl⟩

/-- **The null root is a null vector** of the extended Cartan matrix. -/
theorem sum_cartan_mul_nullRoot (o : Option I) :
    ∑ p, (extendedDatum hC).cartan o p * nullRoot C p = 0 := by
  have h := FurtherNotions.sum_cartan_mul_kacLabel hC.1 hC.2.1 o
  rw [← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [nullRoot_eq_sum, FurtherNotions.sum_kacLabel_apply]
  rfl

/-- **The extended Cartan datum is the only one** that extends the datum of the Lie algebra and
has the null root as a null vector. -/
theorem eq_extendedDatum {D : CartanDatum (Option I)}
    (hcartan : ∀ i j, D.cartan (some i) (some j) = C.cartan i j) (hd : ∀ i, D.d (some i) = C.d i)
    (hnull : ∀ o, ∑ p, D.cartan o p * nullRoot C p = 0) : D = extendedDatum hC :=
  ((FurtherNotions.isUntwistedAffine_iff hC.1 hC.2.1).1
    { cartan := hcartan
      d := hd
      sum_mul_label := fun o => by
        rw [← hnull o]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [nullRoot_eq_sum, FurtherNotions.sum_kacLabel_apply]
      label_none := rfl
      label_some := FurtherNotions.coe_kacLabel_some C }).1

/-- The square length of a combination of the nodes, of which the node `0` counts as `-θ`. -/
theorem rootNorm_extendedDatum (β : Option I → ℤ) :
    (extendedDatum hC).rootNorm β =
      C.rootNorm fun i => β (some i) - β none * C.highestRoot i := by
  set D := extendedDatum hC with hD
  set μ : Option I →₀ ℤ := Finsupp.equivFunOnFinite.symm β with hμ
  have hp : ∀ o, (RootDatum.rootLattice D).pairing o μ = D.d o * D.toWeight β o := fun o => by
    have h1 : μ = ∑ p, β p • Finsupp.single p 1 := by
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact (Finsupp.univ_sum_single μ).symm
    rw [h1, map_sum, D.toWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_zsmul, smul_eq_mul, mul_left_comm]
    congr 1
    exact ((RootDatum.rootLattice D).pairing_root p o).trans (D.symm p o)
  have hf : C.finiteWeight μ = fun i => β (some i) - β none * C.highestRoot i := rfl
  obtain ⟨h1, h2⟩ := CartanDatum.rootLattice_affineExtension_pairing hC.1 hC.2.1 μ
  rw [← hf]
  have hsplit : C.finiteWeight μ = (fun i => β (some i)) - β none • C.highestRoot := by
    rw [hf]; rfl
  calc D.rootNorm β = ∑ o, β o * (D.d o * D.toWeight β o) := rfl
    _ = β none * (RootDatum.rootLattice D).pairing none μ +
        ∑ i, β (some i) * (RootDatum.rootLattice D).pairing (some i) μ := by
      rw [Fintype.sum_option, hp none]
      simp only [hp]
    _ = C.form (fun i => β (some i)) (C.toWeight (C.finiteWeight μ)) -
        β none * C.form (C.finiteWeight μ) (C.toWeight C.highestRoot) := by
      rw [show (RootDatum.rootLattice D).pairing none μ = _ from h2]
      simp only [show ∀ i, (RootDatum.rootLattice D).pairing (some i) μ = _ from h1]
      simp only [CartanDatum.form]
      ring
    _ = C.rootNorm (C.finiteWeight μ) := by
      rw [C.form_toWeight_comm (C.finiteWeight μ), CartanDatum.rootNorm]
      conv_rhs => rw [hsplit]
      rw [C.form_sub_left, C.form_smul_left, ← hsplit]

/-- **The extended Cartan matrix is of affine type**: its form is positive semidefinite, and the
vectors of square length zero are the multiples of the null root. -/
theorem rootNorm_extendedDatum_nonneg (β : Option I → ℤ) :
    0 ≤ (extendedDatum hC).rootNorm β ∧
      ((extendedDatum hC).rootNorm β = 0 ↔ β = β none • ⇑(nullRoot C)) := by
  rw [rootNorm_extendedDatum]
  set γ : I → ℤ := fun i => β (some i) - β none * C.highestRoot i with hγ
  have hβ : β = β none • ⇑(nullRoot C) ↔ γ = 0 := by
    simp only [funext_iff, Option.forall, Pi.smul_apply, nullRoot_apply.1, nullRoot_apply.2, hγ,
      smul_eq_mul, mul_one, true_and, Pi.zero_apply, sub_eq_zero]
  rw [hβ]
  rcases eq_or_ne γ 0 with h | h
  · simp [h, CartanDatum.rootNorm, CartanDatum.form]
  · have := hC.1 γ h
    exact ⟨this.le, by simp [this.ne', h]⟩

/-- The extended Cartan matrix is not of finite type. -/
theorem not_isFiniteType_extendedDatum : ¬ (extendedDatum hC).IsFiniteType := fun h => by
  have h0 := h (nullRoot C) fun h0 => by simpa [nullRoot_apply.1] using congrFun h0 none
  exact h0.ne' ((rootNorm_extendedDatum_nonneg hC _).2.2 (by simp [nullRoot_apply.1]))

include hC in
/-- The coefficients of the null root are positive. -/
theorem nullRoot_pos (p : Option I) : 0 < nullRoot C p := by
  cases p with
  | none => simp [nullRoot_apply.1]
  | some i =>
    have h := (hC.1.isGreatest_highestRoot hC.2.1).2 (C.single_mem_roots i) i
    rw [nullRoot_apply.2]
    exact zero_lt_one.trans_le (by simpa using h)

/-- The null root is a positive null vector of the extended Cartan matrix. -/
theorem isPositiveNullVector_nullRoot :
    Published3.Coxeter.IsPositiveNullVector (extendedDatum hC).cartan (nullRoot C) :=
  ⟨nullRoot_pos hC, funext (sum_cartan_mul_nullRoot hC)⟩

/-- **Positive affine roots are sums of simple ones**: for a root `α` of the Lie algebra and `n ≥ 1`
the root `α + n δ` has natural coefficients in the simple roots of the extended datum.  Its square
length is that of `α`. -/
theorem add_mul_nullRoot_nonneg {α : I → ℤ} (hα : α ∈ C.roots) {n : ℤ} (hn : 1 ≤ n) :
    (∀ p : Option I, 0 ≤ p.elim 0 α + n * nullRoot C p) ∧
      (extendedDatum hC).rootNorm (fun p => p.elim 0 α + n * nullRoot C p) = C.rootNorm α := by
  refine ⟨fun p => ?_, ?_⟩
  · cases p with
    | none => simpa [nullRoot_apply.1] using zero_le_one.trans hn
    | some i =>
      have h := (hC.1.isGreatest_highestRoot hC.2.1).2 (neg_mem_roots hα) i
      have h' := mul_le_mul_of_nonneg_right hn (nullRoot_pos hC (some i)).le
      rw [nullRoot_apply.2] at h' ⊢
      simp only [Pi.neg_apply, Option.elim_some] at h ⊢
      linarith
  · rw [rootNorm_extendedDatum]
    congr 1
    ext i
    simp [nullRoot_apply.1, nullRoot_apply.2]

/-! ### Small ranks, with the node `0` first -/

/-- The Cartan datum of type `G₂` is that of a simple Lie algebra. -/
theorem isSimple_typeG2 : typeG2.IsSimple :=
  ⟨typeG2_isFiniteType_and_isIndecomposable.1, typeG2_isFiniteType_and_isIndecomposable.2, 0, rfl⟩

/-- Type `A₁`: two nodes that are joined by a double bond. -/
theorem extendedDatum_typeA1 :
    (extendedDatum isSimple_typeA1).cartan.submatrix ![none, some 0] ![none, some 0] =
        !![2, -2; -2, 2] ∧
      (extendedDatum isSimple_typeA1).d ∘ ![none, some 0] = ![1, 1] ∧
      nullRoot (typeA 1) ∘ ![none, some 0] = ![1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [extendedDatum, typeA1_highestRoot, corootPairing] <;> decide
  · ext i
    fin_cases i <;> simp [extendedDatum, typeA1_highestRoot] <;> decide
  · ext i
    fin_cases i <;> simp [nullRoot_apply.1, nullRoot_apply.2, typeA1_highestRoot]

/-- Type `A₂`: a cycle of three nodes. -/
theorem extendedDatum_typeA2 :
    (extendedDatum isSimple_typeA2).cartan.submatrix ![none, some 0, some 1]
        ![none, some 0, some 1] = !![2, -1, -1; -1, 2, -1; -1, -1, 2] ∧
      (extendedDatum isSimple_typeA2).d ∘ ![none, some 0, some 1] = ![1, 1, 1] ∧
      nullRoot (typeA 2) ∘ ![none, some 0, some 1] = ![1, 1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [extendedDatum, typeA2_highestRoot, corootPairing] <;> decide
  · ext i
    fin_cases i <;> simp [extendedDatum, typeA2_highestRoot] <;> decide
  · ext i
    fin_cases i <;> simp [nullRoot_apply.1, nullRoot_apply.2, typeA2_highestRoot]

/-- Type `B₂`, whose first node is the short one: the node `0` is joined to the short node. -/
theorem extendedDatum_typeB2 :
    (extendedDatum isSimple_typeB2).cartan.submatrix ![none, some 0, some 1]
        ![none, some 0, some 1] = !![2, -1, 0; -2, 2, -2; 0, -1, 2] ∧
      (extendedDatum isSimple_typeB2).d ∘ ![none, some 0, some 1] = ![2, 1, 2] ∧
      nullRoot typeB2 ∘ ![none, some 0, some 1] = ![1, 2, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [extendedDatum, typeB2_highestRoot, corootPairing] <;> decide
  · ext i
    fin_cases i <;> simp [extendedDatum, typeB2_highestRoot] <;> decide
  · ext i
    fin_cases i <;> simp [nullRoot_apply.1, nullRoot_apply.2, typeB2_highestRoot]

/-- Type `G₂`, whose first node is the short one: the node `0` is joined to the long node. -/
theorem extendedDatum_typeG2 :
    (extendedDatum isSimple_typeG2).cartan.submatrix ![none, some 0, some 1]
        ![none, some 0, some 1] = !![2, 0, -1; 0, 2, -3; -1, -1, 2] ∧
      (extendedDatum isSimple_typeG2).d ∘ ![none, some 0, some 1] = ![3, 1, 3] ∧
      nullRoot typeG2 ∘ ![none, some 0, some 1] = ![1, 3, 2] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [extendedDatum, typeG2_highestRoot, corootPairing] <;> decide
  · ext i
    fin_cases i <;> simp [extendedDatum, typeG2_highestRoot] <;> decide
  · ext i
    fin_cases i <;> simp [nullRoot_apply.1, nullRoot_apply.2, typeG2_highestRoot]

end ComparisonTheorems.DrinfeldJimbo.ExtendedSanity
