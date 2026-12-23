import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule

/-!
# Coloured numbers of conjugate braids

The R-matrix is natural in both modules and commutes with `K_2ρ ⊗ K_2ρ`, so followed by the flip it
carries the pivots of the colours of two neighbouring strands to each other. A closed braid and
its conjugate, coloured compatibly, therefore have the same number.

## Main statements

* `Canon.LusztigSpecialisation.IsRMatrixAction.braidHom_mul_map_colouredPivot`
* `Canon.LusztigSpecialisation.IsColouredInvariant.conjugate`: invariance under conjugation.
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

open QuantumGroup (rMatrixMonomialE rMatrixMonomialF exists_halfRootVectors posHom negHom
  prod_pow_mem_degreePart K_mul_posHom K_mul_negHom)
open RootDatum.TriangularModel
open NegativeHalf (qVar_pow_ne_one)

variable {I : Type*} {D : CartanDatum I}

/-- `K γ` passes the monomial in the `E β` at the cost of a power of `q`. -/
lemma exists_K_mul_rMatrixMonomialE (hD : D.IsFiniteType) {word : List I}
    (hw : D.IsReducedWord word) (γ : I →₀ ℤ) (m : Fin word.length → ℕ) :
    (QuantumGroup.K γ : GenericQuantumGroup D) *
        rMatrixMonomialE D.rootLattice qVar word m =
      ((qVar ^ D.form γ (∑ r, m r • D.wordRoot word r) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (rMatrixMonomialE D.rootLattice qVar word m * QuantumGroup.K γ) ∧
    (QuantumGroup.K γ : GenericQuantumGroup D) *
        rMatrixMonomialF D.rootLattice qVar word m =
      ((qVar ^ (-D.form γ (∑ r, m r • D.wordRoot word r)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (rMatrixMonomialF D.rootLattice qVar word m * QuantumGroup.K γ) := by
  obtain ⟨P, Q, h⟩ := exists_halfRootVectors qVar_pow_ne_one hD hw
  have hP : (List.ofFn fun r => QuantumGroup.rootVectorE D.rootLattice qVar word r ^ m r).prod =
      posHom D qVar (List.ofFn fun r => P r ^ m r).prod := by
    simp [map_list_prod, List.map_ofFn, Function.comp_def, fun r => (h r).2.2.1]
  have hQ : (List.ofFn fun r => QuantumGroup.rootVectorF D.rootLattice qVar word r ^ m r).prod =
      negHom D qVar (List.ofFn fun r => Q r ^ m r).prod := by
    simp [map_list_prod, List.map_ofFn, Function.comp_def, fun r => (h r).2.2.2]
  have hPd := prod_pow_mem_degreePart P _ (fun r => (h r).1) m
  have hQd := prod_pow_mem_degreePart Q _ (fun r => (h r).2.1) m
  constructor
  · rw [rMatrixMonomialE, prod_ofFn_smul, hP, mul_smul_comm, smul_mul_assoc, K_mul_posHom,
      Pos.twist_of_mem hPd, map_smul, smul_mul_assoc, smul_comm]
  · rw [rMatrixMonomialF, prod_ofFn_smul, hQ, mul_smul_comm, smul_mul_assoc, K_mul_negHom,
      Pos.twist_of_mem hQd, map_smul, smul_mul_assoc, smul_comm, map_neg, LinearMap.neg_apply]

variable [Fintype I] {k : Type*} [Field k] [CharZero k] {ζ s : kˣ} {word : List I}

section Action

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]
  {W : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]

omit [Fintype I] in
/-- On modules of type one maps out of the tensor product are determined on weight vectors. -/
lemma ext_weightSpace_tmul {P : Type*} [AddCommGroup P] [Module k P] (hV : IsTypeOne D ζ V)
    (hW : IsTypeOne D ζ W) {f g : V ⊗[k] W →ₗ[k] P}
    (h : ∀ μ ν, ∀ v ∈ weightSpace D ζ V μ, ∀ w ∈ weightSpace D ζ W ν,
      f (v ⊗ₜ w) = g (v ⊗ₜ w)) : f = g := by
  refine TensorProduct.ext' fun v w => ?_
  refine Submodule.iSup_induction (motive := fun v => f (v ⊗ₜ w) = g (v ⊗ₜ w))
    _ (hV ▸ Submodule.mem_top (x := v)) (fun μ v hv => ?_) (by simp)
    (fun a b ha hb => by simp [add_tmul, ha, hb])
  refine Submodule.iSup_induction (motive := fun w => f (v ⊗ₜ w) = g (v ⊗ₜ w))
    _ (hW ▸ Submodule.mem_top (x := w)) (fun ν w hw => h μ ν v hv w hw) (by simp)
    (fun a b ha hb => by simp [tmul_add, ha, hb])

/-- The R-matrix commutes with `K_2ρ ⊗ K_2ρ`. -/
lemma IsRMatrixAction.comp_map_pivotalElement (hD : D.IsFiniteType)
    {R : V ⊗[k] W →ₗ[k] V ⊗[k] W} (h : IsRMatrixAction D ζ s word V W R) :
    R ∘ₗ TensorProduct.map (DistribSMul.toLinearMap k V (pivotalElement D ζ))
        (DistribSMul.toLinearMap k W (pivotalElement D ζ)) =
      TensorProduct.map (DistribSMul.toLinearMap k V (pivotalElement D ζ))
        (DistribSMul.toLinearMap k W (pivotalElement D ζ)) ∘ₗ R := by
  obtain ⟨-, hw, hV, hW, h⟩ := h
  refine ext_weightSpace_tmul hV hW fun μ ν v hv w hw₁ => ?_
  obtain ⟨hfin, hR⟩ := h μ ν v hv w hw₁
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply,
    pivotalElement_smul_mem hv, pivotalElement_smul_mem hw₁, smul_tmul_smul, map_smul, hR,
    map_finsum _ hfin, smul_finsum' _ hfin]
  refine finsum_congr fun m => ?_
  obtain ⟨hE, hF⟩ := exists_K_mul_rMatrixMonomialE hD hw.1 D.twoRho m
  have key : ∀ (a : lusztigForm D) (c : ℤ),
      (QuantumGroup.K D.twoRho : GenericQuantumGroup D) * (a : GenericQuantumGroup D) =
        ((qVar ^ c : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          ((a : GenericQuantumGroup D) * QuantumGroup.K D.twoRho) →
      pivotalElement D ζ * ofForm D ζ a =
        ((ζ ^ c : kˣ) : k) • (ofForm D ζ a * pivotalElement D ζ) := by
    intro a c hc
    have e : lusztigForm.K D D.twoRho * a =
        LaurentPolynomial.T c • (a * lusztigForm.K D D.twoRho) := Subtype.ext (by
      rw [MulMemClass.coe_mul, SetLike.val_smul, MulMemClass.coe_mul,
        QuantumGroup.laurent_smul_def, rationalLaurentHom_T]
      exact hc)
    rw [pivotalElement, ← map_mul, e, ofForm_smul, evalLaurent_T, map_mul]
  rw [rMatrixTerm, map_smul, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply,
    DistribSMul.toLinearMap_apply, smul_smul (pivotalElement D ζ), smul_smul (pivotalElement D ζ),
    key (formMonomialE D word m) _ (by rw [coe_formMonomialE]; exact hE),
    key (formMonomialF D word m) _ (by rw [coe_formMonomialF]; exact hF), smul_assoc, smul_assoc,
    mul_smul (ofForm D ζ (formMonomialE D word m)), mul_smul (ofForm D ζ (formMonomialF D word m)), pivotalElement_smul_mem hv,
    pivotalElement_smul_mem hw₁]
  simp only [smul_comm (ofForm D ζ (formMonomialE D word m)), smul_comm (ofForm D ζ (formMonomialF D word m)), smul_tmul_smul, smul_smul]
  congr 1
  simp only [zpow_neg, Units.val_inv_eq_inv_val]
  field_simp

/-- The R-matrix is natural in both modules. -/
lemma IsRMatrixAction.comp_map {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [Module (LusztigSpecialisation D ζ) V'] [IsScalarTower k (LusztigSpecialisation D ζ) V']
    [AddCommGroup W'] [Module k W'] [Module (LusztigSpecialisation D ζ) W']
    [IsScalarTower k (LusztigSpecialisation D ζ) W'] {R : V ⊗[k] W →ₗ[k] V ⊗[k] W}
    {R' : V' ⊗[k] W' →ₗ[k] V' ⊗[k] W'} (h : IsRMatrixAction D ζ s word V W R)
    (h' : IsRMatrixAction D ζ s word V' W' R') (f : V →ₗ[LusztigSpecialisation D ζ] V')
    (g : W →ₗ[LusztigSpecialisation D ζ] W') :
    R' ∘ₗ TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) =
      TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) ∘ₗ R := by
  obtain ⟨-, -, hV, hW, h⟩ := h
  obtain ⟨-, -, -, -, h'⟩ := h'
  refine ext_weightSpace_tmul hV hW fun μ ν v hv w hw₁ => ?_
  obtain ⟨hfin, hR⟩ := h μ ν v hv w hw₁
  have hf : f v ∈ weightSpace D ζ V' μ := by
    rw [mem_weightSpace] at hv ⊢
    exact ⟨fun i => by rw [← map_smul, hv.1 i, f.map_smul_of_tower],
      fun i t => by rw [← map_smul, hv.2 i t, f.map_smul_of_tower]⟩
  have hg : g w ∈ weightSpace D ζ W' ν := by
    rw [mem_weightSpace] at hw₁ ⊢
    exact ⟨fun i => by rw [← map_smul, hw₁.1 i, g.map_smul_of_tower],
      fun i t => by rw [← map_smul, hw₁.2 i t, g.map_smul_of_tower]⟩
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.coe_restrictScalars,
    (h' μ ν _ hf _ hg).2, hR, map_finsum _ hfin]
  refine finsum_congr fun m => ?_
  simp [rMatrixTerm]

end Action

section Pivot

variable {J : Type*} {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)]

/-- The flip after the R-matrix exchanges the pivots of two colours. -/
lemma IsRMatrixAction.comp_map_colouredPivot (hD : D.IsFiniteType)
    {R : (∀ l, V l) ⊗[k] (∀ l, V l) →ₗ[k] (∀ l, V l) ⊗[k] (∀ l, V l)}
    (h : IsRMatrixAction D ζ s word (∀ l, V l) (∀ l, V l) R) (a b : J) :
    ((TensorProduct.comm k (∀ l, V l) (∀ l, V l)).toLinearMap ∘ₗ R) ∘ₗ
        TensorProduct.map (colouredPivot D ζ V a) (colouredPivot D ζ V b) =
      TensorProduct.map (colouredPivot D ζ V b) (colouredPivot D ζ V a) ∘ₗ
        ((TensorProduct.comm k (∀ l, V l) (∀ l, V l)).toLinearMap ∘ₗ R) := by
  classical
  let P : J → (∀ l, V l) →ₗ[LusztigSpecialisation D ζ] (∀ l, V l) := fun j =>
    LinearMap.single (LusztigSpecialisation D ζ) V j ∘ₗ LinearMap.proj j
  have hP : ∀ j, colouredPivot D ζ V j =
      DistribSMul.toLinearMap k (∀ l, V l) (pivotalElement D ζ) ∘ₗ (P j).restrictScalars k := by
    intro j
    refine LinearMap.ext fun v => ?_
    simp only [colouredPivot_apply, P, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      LinearMap.coe_single, LinearMap.coe_proj, Function.eval, DistribSMul.toLinearMap_apply]
    exact Pi.single_smul j _ _
  refine TensorProduct.ext' fun v w => ?_
  have e₁ := LinearMap.congr_fun (h.comp_map_pivotalElement hD) ((P a v) ⊗ₜ (P b w))
  have e₂ := LinearMap.congr_fun (h.comp_map h (P a) (P b)) (v ⊗ₜ w)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.coe_restrictScalars] at e₁ e₂
  simp only [hP, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe]
  rw [e₁, e₂]
  generalize R (v ⊗ₜ w) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add p q hp hq => simp only [map_add, hp, hq]

end Pivot

omit [Fintype I] [CharZero k] in
/-- An operator that exchanges two endomorphisms, on two places of a tensor power. -/
lemma pairMap_mul_map {M : Type*} [AddCommGroup M] [Module k M] {ι : Type*} [DecidableEq ι]
    {T : Module.End k (M ⊗[k] M)} {i j : ι} (hij : i ≠ j) (f : ι → Module.End k M)
    (hT : T ∘ₗ TensorProduct.map (f i) (f j) = TensorProduct.map (f j) (f i) ∘ₗ T) :
    pairMap T hij * PiTensorProduct.map f =
      PiTensorProduct.map (f ∘ Equiv.swap i j) * pairMap T hij := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, pairMap_tprod,
    PiTensorProduct.map_tprod]
  have e := LinearMap.congr_fun hT (v i ⊗ₜ v j)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at e
  rw [e]
  generalize T (v i ⊗ₜ v j) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp only [TensorProduct.map_tmul, insertPair_tmul, PiTensorProduct.map_tprod]
    refine congrArg _ (funext fun l => ?_)
    rcases eq_or_ne l j with rfl | hj
    · simp
    rcases eq_or_ne l i with rfl | hi
    · simp [Function.update_of_ne hj]
    simp [Function.update_of_ne hj, Function.update_of_ne hi, Equiv.swap_apply_of_ne_of_ne hi hj]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {J : Type*} {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)]

/-- The action of a braid carries the pivots of the colours of the strands along its
permutation. -/
theorem IsRMatrixAction.braidHom_mul_map_colouredPivot (hD : D.IsFiniteType)
    {R : (∀ l, V l) ⊗[k] (∀ l, V l) →ₗ[k] (∀ l, V l) ⊗[k] (∀ l, V l)}
    (hR : IsRMatrixAction D ζ s word (∀ l, V l) (∀ l, V l) R) {n : ℕ}
    {ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, ∀ l, V l))ˣ}
    (hρ : ∀ i, (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) =
      pairMap ((TensorProduct.comm k (∀ l, V l) (∀ l, V l)).toLinearMap ∘ₗ R)
        (EnhancedYangBaxterOperator.left_ne_right i))
    (γ : BraidGroup n) : ∀ c : Fin n → J,
    (ρ γ : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) *
        PiTensorProduct.map (fun p => colouredPivot D ζ V (c p)) =
      PiTensorProduct.map (fun p => colouredPivot D ζ V (c ((BraidGroup.toPerm γ).symm p))) *
        (ρ γ : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) := by
  have hgen : ∀ (i : Fin (n - 1)) (c : Fin n → J),
      (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) *
          PiTensorProduct.map (fun p => colouredPivot D ζ V (c p)) =
        PiTensorProduct.map (fun p => colouredPivot D ζ V
          (c (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) p))) *
          (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) := fun i c => by
    rw [hρ i]; exact pairMap_mul_map _ _ (hR.comp_map_colouredPivot hD _ _)
  induction γ using BraidGroup.induction_on with
  | one => intro c; simp [← Equiv.Perm.inv_def]
  | σ_mul i b hb =>
    intro c
    rw [map_mul, Units.val_mul, mul_assoc, hb, ← mul_assoc, hgen, mul_assoc, map_mul,
      BraidGroup.toPerm_σ, Equiv.Perm.mul_def]
    simp [Equiv.symm_swap]
  | inv_σ_mul i b hb =>
    intro c
    have e := hgen i fun p => c ((BraidGroup.toPerm b).symm
      (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) p))
    simp only [Equiv.swap_apply_self] at e
    rw [map_mul, Units.val_mul, mul_assoc, hb, ← mul_assoc, map_inv,
      show (fun p => colouredPivot D ζ V (c ((BraidGroup.toPerm ((BraidGroup.σ i)⁻¹ * b)).symm p))) =
        fun p => colouredPivot D ζ V (c ((BraidGroup.toPerm b).symm
          (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) p))) from funext fun p => by
        simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]]
    rw [← mul_assoc (PiTensorProduct.map _)]
    congr 1
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_assoc, Units.mul_inv, mul_one]

/-- The number of a closed braid is that of every conjugate braid, coloured compatibly. -/
theorem IsColouredInvariant.conjugate (hD : D.IsFiniteType) {n : ℕ} {β : BraidGroup n}
    {colour : Fin n → J} {x : k} (hx : IsColouredInvariant D ζ s V β colour x)
    (γ : BraidGroup n) :
    IsColouredInvariant D ζ s V (γ * β * γ⁻¹) (colour ∘ (BraidGroup.toPerm γ).symm) x := by
  obtain ⟨-, hfd, hV, hc, word, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  refine .of_trace ⟨hD, hfd, hV, fun p => ?_, word, R, ρ, hR, hρ, ?_⟩
  · simp only [map_mul, map_inv, Function.comp_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact hc _
  · have e := hR.braidHom_mul_map_colouredPivot hD hρ γ colour
    simp only [map_mul, map_inv, Units.val_mul, Function.comp_apply]
    calc _ = LinearMap.trace k _ ((ρ β : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) *
          (↑(ρ γ)⁻¹ * (PiTensorProduct.map (fun p =>
            colouredPivot D ζ V (colour ((BraidGroup.toPerm γ).symm p))) * ↑(ρ γ)))) := by
          rw [← e, Units.inv_mul_cancel_left]
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, LinearMap.trace_mul_comm]
          simp only [mul_assoc]

end Canon.LusztigSpecialisation

end
