import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Operator
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorAction

/-!
# The R-matrix commutes with the action at every parameter

The swap after the R-matrix is a map of modules `X ⊗ Y → Y ⊗ X`. The value of the series of the
quasi-R-matrix carries the comultiplication of a divided power to its conjugate by the bar
involution, and the scalar of the weights carries this conjugate to the opposite comultiplication.

## Main definitions

* `Canon.LusztigSpecialisation.rMatrixCommutor`: the swap after the R-matrix.

## Main statements

* `Canon.LusztigSpecialisation.rMatrixCommutor_comp_action`: it is a map of modules.
* `Canon.LusztigSpecialisation.isRMatrixCommutor_rMatrixCommutor`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finsupp TensorProduct
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

section Pair

variable {X Y : FinDimModule k (LusztigSpecialisation D ζ)}

/-- An element acts on a tensor product as its comultiplication in the form. -/
lemma action_ofForm_eq_pairAction (a : lusztigForm D) :
    (X ⊗ Y : FinDimModule k _).action (ofForm D ζ a) =
      pairAction D ζ X Y (Coalgebra.comul (R := LaurentPolynomial ℚ) a) := by
  obtain ⟨S, hS⟩ :=
    TensorProduct.exists_finset (Coalgebra.comul (R := LaurentPolynomial ℚ) a)
  refine TensorProduct.ext' fun x y => ?_
  refine (smul_tmul_of_comul_eq_sum
    (comul_ofForm_of_eq_sum hS) X Y x y).trans ?_
  rw [hS, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ =>
    (pairAction_tmul (D := D) (ζ := ζ) (V := X) (W := Y) j.1 j.2 x y).symm

/-- Exchanging the factors of an element is exchanging the modules. -/
lemma pairAction_comm (z : lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) (t : X ⊗[k] Y) :
    pairAction D ζ Y X z (TensorProduct.comm k X Y t) =
      TensorProduct.comm k X Y (pairAction D ζ X Y (TensorProduct.comm _ _ _ z) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h']
  | tmul x y =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul a b => simp

end Pair

variable [Fintype I] {s : kˣ}

omit [Fintype I] in
/-- The root `α_i` in fundamental coordinates. -/
lemma rootHom_single_apply (i j : I) :
    D.weightLattice.rootHom (single i (1 : ℤ)) j = D.a j i := by
  rw [CartanDatum.weightLattice_rootHom_apply]
  simp [CartanDatum.rootLattice]

omit [CharZero k] in
/-- The power of `s` at multiples of a simple root. -/
lemma zpow_weightExponent_root (hD : D.IsFiniteType) (hs : s ^ D.weightDenominator = ζ)
    (μ : I → ℤ) (i : I) (c : ℤ) :
    s ^ ((D.symmetriserGcd : ℤ) *
      D.weightExponent μ (c • D.weightLattice.rootHom (single i 1))) =
        (ζ ^ D.d i) ^ (c * μ i) := by
  have e : D.weightExponent μ (c • D.weightLattice.rootHom (single i 1)) =
      c * D.weightExponent μ (D.weightLattice.rootHom (single i 1)) :=
    map_zsmul (AddMonoidHom.mk' (D.weightExponent μ) fun a b => D.weightExponent_add_right μ a b)
      c _
  rw [e, mul_left_comm, hD.gcd_mul_weightExponent_root, mul_left_comm, zpow_mul, zpow_natCast, hs,
    ← zpow_natCast ζ (D.d i), ← zpow_mul]
  congr 1
  ring

omit [CharZero k] in
/-- The change of the power of `s` when the two weights move by multiples of a simple root. -/
lemma zpow_weightExponent_shift (hD : D.IsFiniteType) (hs : s ^ D.weightDenominator = ζ)
    (μ ν : I → ℤ) (i : I) (a b : ℤ) :
    s ^ ((D.symmetriserGcd : ℤ) * D.weightExponent
        (μ + a • D.weightLattice.rootHom (single i 1))
        (ν + b • D.weightLattice.rootHom (single i 1))) =
      s ^ ((D.symmetriserGcd : ℤ) * D.weightExponent μ ν) *
        (ζ ^ D.d i) ^ (b * μ i + a * ν i + 2 * (a * b)) := by
  have h2 : D.weightLattice.rootHom (single i (1 : ℤ)) i = 2 := by
    rw [rootHom_single_apply, D.a_self]
  simp only [D.weightExponent_add_left, D.weightExponent_add_right, mul_add, zpow_add,
    D.weightExponent_comm (a • D.weightLattice.rootHom (single i 1)) ν,
    zpow_weightExponent_root hD hs, Pi.smul_apply, h2, smul_eq_mul]
  simp only [mul_assoc, ← zpow_add]
  congr 2
  ring

variable {X Y : FinDimModule k (LusztigSpecialisation D ζ)}
  (hX : IsTypeOne D ζ X) (hY : IsTypeOne D ζ Y)

/-- The scalar of the weights on a term of the conjugate comultiplication of `E_i^(r)`. -/
private lemma weightScalar_mul_bar_dividedE (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (i : I) (a j : ℕ) (c : LaurentPolynomial ℚ) :
    weightScalar hX hY (fun μ ν => ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k)) *
        pairAction D ζ X Y ((c • lusztigForm.dividedE D i a) ⊗ₜ
          (lusztigForm.dividedE D i j * lusztigForm.K D (single i (-(a : ℤ))))) =
      pairAction D ζ X Y ((lusztigForm.K D (single i (j : ℤ)) * lusztigForm.dividedE D i a) ⊗ₜ
          (c • lusztigForm.dividedE D i j)) *
        weightScalar hX hY
          fun μ ν => ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k) := by
  refine ext_weight_tmul hX hY fun μ v hv ν w hw => ?_
  have hα : ∀ (r : ℕ) (ρ : I → ℤ), (fun l => ρ l + r * D.a l i) =
      ρ + (r : ℤ) • D.weightLattice.rootHom (single i 1) := fun r ρ => funext fun l => by
    simp only [Pi.add_apply, Pi.smul_apply, rootHom_single_apply, smul_eq_mul]
  have hv' := hα a μ ▸ dividedE_smul_mem_weightSpace_add i hv a
  have hw' := hα j ν ▸ dividedE_smul_mem_weightSpace_add i hw j
  rw [Module.End.mul_apply, Module.End.mul_apply, pairAction_tmul (V := X) (W := Y),
    weightScalar_tmul hX hY _ hv hw, LinearMap.map_smul, pairAction_tmul (V := X) (W := Y),
    ofForm_smul, ofForm_smul, map_mul, map_mul, mul_smul, mul_smul, smul_assoc, smul_assoc,
    K_single_smul_of_weight hw, K_single_smul_of_weight hv',
    smul_comm (ofForm D ζ (lusztigForm.dividedE D i j))]
  simp only [← TensorProduct.smul_tmul' (R' := k), tmul_smul, LinearMap.map_smul, smul_smul,
    weightScalar_tmul hX hY _ hv' hw', zpow_weightExponent_shift hD hs]
  congr 1
  simp only [← zpow_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rootHom_single_apply, D.a_self]
  rw [show (μ i + (a : ℤ) * 2) * j = ν i * -a + (j * μ i + a * ν i + 2 * (a * j)) by ring,
    zpow_add _ (ν i * -(a : ℤ))]
  simp only [Units.val_mul]
  ring

/-- The scalar of the weights on a term of the conjugate comultiplication of `F_i^(r)`. -/
private lemma weightScalar_mul_bar_dividedF (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (i : I) (a j : ℕ) (c : LaurentPolynomial ℚ) :
    weightScalar hX hY (fun μ ν => ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k)) *
        pairAction D ζ X Y ((c • (lusztigForm.K D (single i (j : ℤ)) *
          lusztigForm.dividedF D i a)) ⊗ₜ lusztigForm.dividedF D i j) =
      pairAction D ζ X Y (lusztigForm.dividedF D i a ⊗ₜ
          (c • (lusztigForm.dividedF D i j * lusztigForm.K D (single i (-(a : ℤ)))))) *
        weightScalar hX hY
          fun μ ν => ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k) := by
  refine ext_weight_tmul hX hY fun μ v hv ν w hw => ?_
  have hα : ∀ (r : ℕ) (ρ : I → ℤ), (fun l => ρ l - r * D.a l i) =
      ρ + (-(r : ℤ)) • D.weightLattice.rootHom (single i 1) := fun r ρ => funext fun l => by
    simp only [Pi.add_apply, Pi.smul_apply, rootHom_single_apply, smul_eq_mul, neg_mul,
      sub_eq_add_neg]
  have hv' := hα a μ ▸ dividedF_smul_mem_weightSpace_sub i hv a
  have hw' := hα j ν ▸ dividedF_smul_mem_weightSpace_sub i hw j
  rw [Module.End.mul_apply, Module.End.mul_apply, pairAction_tmul (V := X) (W := Y),
    weightScalar_tmul hX hY _ hv hw, LinearMap.map_smul, pairAction_tmul (V := X) (W := Y),
    ofForm_smul, ofForm_smul, smul_assoc, smul_assoc, map_mul, map_mul, mul_smul, mul_smul,
    K_single_smul_of_weight hv', K_single_smul_of_weight hw,
    smul_comm (ofForm D ζ (lusztigForm.dividedF D i j))]
  simp only [← TensorProduct.smul_tmul' (R' := k), tmul_smul, LinearMap.map_smul, smul_smul,
    weightScalar_tmul hX hY _ hv' hw', zpow_weightExponent_shift hD hs]
  congr 1
  simp only [← zpow_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rootHom_single_apply, D.a_self]
  rw [show ν i * -(a : ℤ) =
      (μ i + -(a : ℤ) * 2) * j + (-(j : ℤ) * μ i + -a * ν i + 2 * (-a * -j)) by ring,
    zpow_add _ ((μ i + -(a : ℤ) * 2) * j)]
  simp only [Units.val_mul]
  ring

/-- The swap after the R-matrix. -/
def rMatrixCommutor (word : List I) (s : kˣ) (hX : IsTypeOne D ζ X) (hY : IsTypeOne D ζ Y) :
    X ⊗[k] Y →ₗ[k] Y ⊗[k] X :=
  (TensorProduct.comm k X Y).toLinearMap ∘ₗ rMatrixOperator word s hX hY

variable {word : List I} (hD : D.IsFiniteType) (hword : D.IsLongestWord word)
  (hs : s ^ D.weightDenominator = ζ)

include hD hword hs

/-- The swap after the R-matrix is the commutor of the R-matrix. -/
theorem isRMatrixCommutor_rMatrixCommutor :
    IsRMatrixCommutor D ζ s word X Y (rMatrixCommutor word s hX hY) :=
  ⟨_, isRMatrixAction_rMatrixOperator hD hword hX hY hs, rfl⟩

omit hs in
/-- The swap after the R-matrix is bijective. -/
theorem bijective_rMatrixCommutor : Function.Bijective (rMatrixCommutor word s hX hY) :=
  (TensorProduct.comm k X Y).bijective.comp (bijective_rMatrixOperator hD hword hX hY)

omit hs in
include hX in
/-- A series identity gives the commutation of the value of the quasi-R-matrix. -/
private lemma seriesAction_mul_eq {φ φ' : MvPowerSeries I
      (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D)}
    (hφ : (Function.support (seriesCoeff D ζ X Y φ)).Finite)
    (hφ' : (Function.support (seriesCoeff D ζ X Y φ')).Finite)
    (h : SemiconjBy (lusztigForm.formRSeries D word) φ φ') :
    seriesAction D ζ X Y (lusztigForm.formRSeries D word) * seriesAction D ζ X Y φ =
      seriesAction D ζ X Y φ' * seriesAction D ζ X Y (lusztigForm.formRSeries D word) := by
  have hΘ := finite_seriesCoeff_formRSeries (W := Y) hD hword hX
  rw [← seriesAction_mul hΘ hφ, ← seriesAction_mul hφ' hΘ, h.eq]

omit hs in
/-- The image of a vector of weights `μ`, `ν` has weight `μ + ν`. -/
lemma rMatrixCommutor_mem_weightSpace (hs' : s ^ D.weightDenominator = ζ) {μ ν : I → ℤ} {x : X}
    {y : Y} (hx : x ∈ weightSpace D ζ X μ) (hy : y ∈ weightSpace D ζ Y ν) :
    rMatrixCommutor word s hX hY (x ⊗ₜ y) ∈
      weightSpace D ζ (Y ⊗ X : FinDimModule k (LusztigSpecialisation D ζ)) (μ + ν) := by
  obtain ⟨-, -, -, -, hR⟩ := isRMatrixAction_rMatrixOperator hD hword hX hY hs'
  rw [rMatrixCommutor, LinearMap.comp_apply, (hR μ ν x hx y hy).2, LinearEquiv.coe_coe,
    ← LinearEquiv.coe_toLinearMap, map_finsum _ (hR μ ν x hx y hy).1]
  refine finsum_induction (p := fun z => z ∈ _) (zero_mem _) (fun a b => add_mem) fun m => ?_
  rw [rMatrixTerm, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  refine Submodule.smul_mem _ _ ?_
  rw [show μ + ν = ν + D.weightLattice.rootHom (-∑ r, m r • D.wordRoot word r) +
    (μ + D.weightLattice.rootHom (∑ r, m r • D.wordRoot word r)) by rw [map_neg]; abel]
  exact tmul_mem_weightSpace
    (ofForm_smul_mem_weightSpace_add (isHomogeneous_formMonomialF hD hword.1 m) hy)
    (ofForm_smul_mem_weightSpace_add (isHomogeneous_formMonomialE hD hword.1 m) hx)

/-- The swap after the R-matrix commutes with the action. -/
theorem rMatrixCommutor_comp_action (a : LusztigSpecialisation D ζ) :
    rMatrixCommutor word s hX hY ∘ₗ (X ⊗ Y : FinDimModule k _).action a =
      (Y ⊗ X : FinDimModule k _).action a ∘ₗ rMatrixCommutor word s hX hY := by
  set P := weightScalar hX hY
    fun μ ν => ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k) with hP
  set Θ := seriesAction D ζ X Y (lusztigForm.formRSeries D word) with hΘ
  -- from the element of the form and the two shapes of its comultiplication
  have key : ∀ (u : lusztigForm D) (z : lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D),
      Θ * pairAction D ζ X Y (Coalgebra.comul (R := LaurentPolynomial ℚ) u) =
        pairAction D ζ X Y z * Θ →
      P * pairAction D ζ X Y z = pairAction D ζ X Y
          (TensorProduct.comm _ _ _ (Coalgebra.comul (R := LaurentPolynomial ℚ) u)) * P →
      rMatrixCommutor word s hX hY ∘ₗ (X ⊗ Y : FinDimModule k _).action (ofForm D ζ u) =
        (Y ⊗ X : FinDimModule k _).action (ofForm D ζ u) ∘ₗ rMatrixCommutor word s hX hY := by
    intro u z h1 h2
    refine LinearMap.ext fun t => ?_
    rw [action_ofForm_eq_pairAction, action_ofForm_eq_pairAction]
    simp only [rMatrixCommutor, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [pairAction_comm, rMatrixOperator, ← hP, ← hΘ, ← Module.End.mul_apply (f := P * Θ),
      mul_assoc, h1, ← mul_assoc, h2, mul_assoc, Module.End.mul_apply]
  refine comp_action_of_generators (X := X ⊗ Y) (Y := Y ⊗ X) _ (fun i r => ?_) (fun i r => ?_)
    (fun γ => ?_) a
  · refine key _ (∑ j ∈ Finset.range (r + 1),
      ((LaurentPolynomial.T ((D.d i : ℤ) * -((j : ℤ) * ((r : ℤ) - j))) : LaurentPolynomial ℚ) •
        lusztigForm.dividedE D i (r - j)) ⊗ₜ
          (lusztigForm.dividedE D i j * lusztigForm.K D (single i (-((r - j : ℕ) : ℤ))))) ?_ ?_
    · have h := seriesAction_mul_eq hX hD hword (Y := Y)
        (finite_seriesCoeff_sum_monomial _ _ _) (finite_seriesCoeff_sum_monomial _ _ _)
        (lusztigForm.semiconjBy_formRSeries_dividedE hD hword i r)
      rw [seriesAction_sum_monomial,
        seriesAction_sum_monomial, ← comul_dividedE_form] at h
      exact h
    · rw [comul_dividedE_form, map_sum, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [TensorProduct.comm_tmul]
        exact weightScalar_mul_bar_dividedE hX hY hD hs i (r - j) j _
  · refine key _ (∑ j ∈ Finset.range (r + 1),
      ((LaurentPolynomial.T ((D.d i : ℤ) * ((j : ℤ) * ((r : ℤ) - j))) : LaurentPolynomial ℚ) •
        (lusztigForm.K D (single i (j : ℤ)) * lusztigForm.dividedF D i (r - j))) ⊗ₜ
          lusztigForm.dividedF D i j) ?_ ?_
    · have h := seriesAction_mul_eq hX hD hword (Y := Y)
        (finite_seriesCoeff_sum_monomial _ _ _) (finite_seriesCoeff_sum_monomial _ _ _)
        (lusztigForm.semiconjBy_formRSeries_dividedF hD hword i r)
      rw [seriesAction_sum_monomial,
        seriesAction_sum_monomial, ← lusztigForm.comul_dividedF] at h
      exact h
    · rw [lusztigForm.comul_dividedF, map_sum, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [TensorProduct.comm_tmul]
        exact weightScalar_mul_bar_dividedF hX hY hD hs i (r - j) j _
  · induction γ using Finsupp.induction_linear with
    | zero =>
      rw [show lusztigForm.K D (0 : I →₀ ℤ) = 1 from
        Subtype.ext (QuantumGroup.K_zero (R := D.rootLattice)), map_one, map_one, map_one]
      rfl
    | add γ δ hγ hδ =>
      rw [show lusztigForm.K D (γ + δ) = lusztigForm.K D γ * lusztigForm.K D δ from
        Subtype.ext (QuantumGroup.K_mul_K _ _).symm, map_mul, map_mul, map_mul,
        Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hγ,
        LinearMap.comp_assoc, hδ, LinearMap.comp_assoc]
    | single i n =>
      refine ext_weight_tmul hX hY fun μ x hx ν y hy => ?_
      have h1 : (X ⊗ Y : FinDimModule k _).action (ofForm D ζ (lusztigForm.K D (single i n)))
          (x ⊗ₜ[k] y) = ((((ζ ^ D.d i) ^ (μ + ν) i) ^ n : kˣ) : k) • (x ⊗ₜ[k] y) :=
        K_single_smul_of_weight (V := (X ⊗ Y : FinDimModule k _)) (tmul_mem_weightSpace hx hy) i n
      have h2 : (Y ⊗ X : FinDimModule k _).action (ofForm D ζ (lusztigForm.K D (single i n)))
          (rMatrixCommutor word s hX hY (x ⊗ₜ[k] y)) =
            ((((ζ ^ D.d i) ^ (μ + ν) i) ^ n : kˣ) : k) •
              rMatrixCommutor word s hX hY (x ⊗ₜ[k] y) :=
        K_single_smul_of_weight (V := (Y ⊗ X : FinDimModule k _))
          (rMatrixCommutor_mem_weightSpace hX hY hD hword hs hx hy) i n
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      exact (congrArg (rMatrixCommutor word s hX hY) h1).trans
        ((map_smul (rMatrixCommutor word s hX hY) _ _).trans h2.symm)

end Canon.LusztigSpecialisation

end
