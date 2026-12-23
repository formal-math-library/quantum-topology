import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open PowerSeries QuantumSl2 TensorProduct

namespace QT.Witnesses.RepresentationTheory.QuantumGroup.SlTwo.Representation

section CoeffMat

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coefficientwise extension `B_n[[h]] → M_ι(ℚ[[h]])` of a ring map `B_n → M_ι(ℚ)`. -/
def coeffMatRingHom (φ : Words n →+* Matrix ι ι ℚ) : (Words n)⟦X⟧ →+* Matrix ι ι ℚ⟦X⟧ where
  toFun a := Matrix.of fun x y => mk fun k => φ (coeff k a) x y
  map_one' := by
    ext x y k
    simp only [Matrix.of_apply, coeff_mk, coeff_one, Matrix.one_apply]
    split_ifs <;> simp_all
  map_mul' a b := by
    ext x y k
    simp only [Matrix.of_apply, coeff_mk, coeff_mul, map_sum, map_mul, Matrix.mul_apply,
      Matrix.sum_apply]
    exact Finset.sum_comm
  map_zero' := by ext x y k; simp
  map_add' a b := by ext x y k; simp

/-- The `k`-th coefficient of an entry of the coefficientwise extension. -/
theorem coeff_coeffMatRingHom (φ : Words n →+* Matrix ι ι ℚ) (a : (Words n)⟦X⟧) (x y : ι)
    (k : ℕ) : coeff k (coeffMatRingHom φ a x y) = φ (coeff k a) x y := by
  simp [coeffMatRingHom]

/-- The coefficientwise extension of a `ℚ`-algebra map, a `ℚ[[h]]`-algebra map. -/
def coeffMat (φ : Words n →ₐ[ℚ] Matrix ι ι ℚ) : (Words n)⟦X⟧ →ₐ[ℚ⟦X⟧] Matrix ι ι ℚ⟦X⟧ :=
  { coeffMatRingHom φ.toRingHom with
    commutes' := fun c => by
      ext x y k
      rw [RingHom.toFun_eq_coe, coeff_coeffMatRingHom, RingHom.algebraMap_toAlgebra', coeff_map,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, Matrix.algebraMap_matrix_apply,
        Matrix.algebraMap_matrix_apply]
      split_ifs <;> simp }

theorem coeff_coeffMat (φ : Words n →ₐ[ℚ] Matrix ι ι ℚ) (a : (Words n)⟦X⟧) (x y : ι)
    (k : ℕ) : coeff k (coeffMat φ a x y) = φ (coeff k a) x y :=
  coeff_coeffMatRingHom φ.toRingHom a x y k

/-- On constant series the extension is `φ` followed by `C`. -/
theorem coeffMat_C (φ : Words n →ₐ[ℚ] Matrix ι ι ℚ) (w : Words n) :
    coeffMat φ (C w) = (φ w).map C := by
  ext x y k
  rw [coeff_coeffMat, Matrix.map_apply, coeff_C, coeff_C]
  split_ifs <;> simp

/-- `X` in `B_n[[h]]` is the scalar `h`. -/
theorem X_eq_algebraMap : (X : (Words n)⟦X⟧) = algebraMap ℚ⟦X⟧ _ X := by
  ext k
  simp only [RingHom.algebraMap_toAlgebra', coeff_map, coeff_X]
  split_ifs <;> simp only [map_one, map_zero]

/-- An extension killing the relations kills their h-adic closure. -/
theorem coeffMat_relationIdeal (φ : Words n →ₐ[ℚ] Matrix ι ι ℚ)
    (h : ∀ r ∈ relations n, coeffMat φ r = 0) {a : (Words n)⟦X⟧} (ha : a ∈ relationIdeal n) :
    coeffMat φ a = 0 := by
  ext x y k
  rw [relationIdeal] at ha
  have hk := SetLike.le_def.1 (iInf_le _ (k + 1)) ha
  let π : Matrix ι ι ℚ⟦X⟧ →+* Matrix ι ι (ℚ⟦X⟧ ⧸ Ideal.span {(X : ℚ⟦X⟧) ^ (k + 1)}) :=
    (Ideal.Quotient.mk _).mapMatrix
  let ψ := π.comp (coeffMat φ).toRingHom
  have hle : TwoSidedIdeal.span (relations n) ⊔ TwoSidedIdeal.span {X ^ (k + 1)} ≤
      TwoSidedIdeal.ker ψ := by
    refine sup_le (TwoSidedIdeal.span_le.2 ?_) (TwoSidedIdeal.span_le.2 ?_)
    · intro r hr
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_ker, ψ, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h r hr, map_zero]
    · rintro r rfl
      have hX : (X : (Words n)⟦X⟧) ^ (k + 1) = algebraMap ℚ⟦X⟧ _ (X ^ (k + 1)) := by
        rw [map_pow, X_eq_algebraMap]
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_ker, ψ, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX, AlgHom.commutes]
      ext x' y'
      simp only [π, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
        Matrix.zero_apply]
      split_ifs
      · rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl
      · exact map_zero _
  have hab := congrFun (congrFun ((TwoSidedIdeal.mem_ker ψ).1 (hle hk)) x) y
  simp only [ψ, π, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.zero_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hab
  simpa only [map_zero, Matrix.zero_apply] using X_pow_dvd_iff.1 hab k (Nat.lt_succ_self k)

/-- The induced `ℚ[[h]]`-algebra map `U_h^{⊗̂ n} → M_ι(ℚ[[h]])`. -/
def liftMat (φ : Words n →ₐ[ℚ] Matrix ι ι ℚ) (h : ∀ r ∈ relations n, coeffMat φ r = 0) :
    TensorPower n →ₐ[ℚ⟦X⟧] Matrix ι ι ℚ⟦X⟧ :=
  RingQuot.liftAlgHom ℚ⟦X⟧ ⟨coeffMat φ, fun a b hab => by
    rw [← sub_eq_zero, ← map_sub]
    exact coeffMat_relationIdeal φ h hab⟩

theorem liftMat_gen (φ : Words n →ₐ[ℚ] Matrix ι ι ℚ) (h : ∀ r ∈ relations n, coeffMat φ r = 0)
    (i : Fin n) (g : Generator) :
    liftMat φ h (gen i g) = (φ (FreeAlgebra.ι ℚ (i, g))).map C := by
  rw [liftMat, gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact coeffMat_C φ _

/-- `(K_i - K_i⁻¹)/(v - v⁻¹)` goes where `H_i` goes when `H_i` goes to a diagonal `±1` matrix. -/
theorem coeffMat_cartanQuotient (φ : Words n →ₐ[ℚ] Matrix ι ι ℚ) (i : Fin n) (d : ι → ℚ)
    (hd : ∀ x, d x = 1 ∨ d x = -1) (hH : φ (FreeAlgebra.ι ℚ (i, .H)) = Matrix.diagonal d) :
    coeffMat φ (cartanQuotient i) = coeffMat φ (wordGen i .H) := by
  set u : ℚ⟦X⟧ := mk fun k => coeff (k + 1) vDiff with hu_def
  have hu : constantCoeff u ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hu_def, coeff_mk, vDiff, coeff_mk]
    norm_num
  have hs : coeffMat φ (mk fun k => coeff (k + 1) (wordExpH i (1 / 2) - wordExpH i (-1 / 2))) =
      u • coeffMat φ (wordGen i .H) := by
    ext x y k
    rw [coeff_coeffMat, Matrix.smul_apply, smul_eq_mul, wordGen, coeffMat_C, Matrix.map_apply,
      coeff_mul_C, hu_def, coeff_mk, coeff_mk, map_sub, wordExpH, wordExpH, coeff_mk, coeff_mk,
      map_sub, map_smul, map_smul, map_pow, hH, vDiff, coeff_mk, Matrix.diagonal_pow]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hxy
    · subst hxy
      rcases hd x with h | h <;> rw [Pi.pow_apply, h]
      · ring
      · have h2 : ((-1 : ℚ) ^ (k + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [show (-1 / 2 : ℚ) = -1 * (1 / 2) by norm_num, mul_pow]
        linear_combination (-((1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ))) * h2
    · simp
  rw [cartanQuotient, map_smul, hs, smul_smul, PowerSeries.inv_mul_cancel _ hu, one_smul]

/-- The extension kills the relations of `U_h^{⊗̂ n}` once `φ` satisfies them on generators, with
`H_i` going to diagonal `±1` matrices. -/
theorem coeffMat_relations (φ : Words n →ₐ[ℚ] Matrix ι ι ℚ) (d : Fin n → ι → ℚ)
    (hd : ∀ i x, d i x = 1 ∨ d i x = -1)
    (hH : ∀ i, φ (FreeAlgebra.ι ℚ (i, .H)) = Matrix.diagonal (d i))
    (hHE : ∀ i, φ (FreeAlgebra.ι ℚ (i, .H) * FreeAlgebra.ι ℚ (i, .E) -
      FreeAlgebra.ι ℚ (i, .E) * FreeAlgebra.ι ℚ (i, .H) - 2 * FreeAlgebra.ι ℚ (i, .E)) = 0)
    (hHF : ∀ i, φ (FreeAlgebra.ι ℚ (i, .H) * FreeAlgebra.ι ℚ (i, .F) -
      FreeAlgebra.ι ℚ (i, .F) * FreeAlgebra.ι ℚ (i, .H) + 2 * FreeAlgebra.ι ℚ (i, .F)) = 0)
    (hEF : ∀ i, φ (FreeAlgebra.ι ℚ (i, .E) * FreeAlgebra.ι ℚ (i, .F) -
      FreeAlgebra.ι ℚ (i, .F) * FreeAlgebra.ι ℚ (i, .E) - FreeAlgebra.ι ℚ (i, .H)) = 0)
    (hc : ∀ i j g g', i ≠ j → φ (FreeAlgebra.ι ℚ (i, g) * FreeAlgebra.ι ℚ (j, g') -
      FreeAlgebra.ι ℚ (j, g') * FreeAlgebra.ι ℚ (i, g)) = 0) :
    ∀ r ∈ relations n, coeffMat φ r = 0 := by
  rintro r (⟨i, rfl | rfl | rfl⟩ | ⟨i, j, g, g', hij, rfl⟩)
  · rw [show wordGen i .H * wordGen i .E - wordGen i .E * wordGen i .H - 2 * wordGen i .E =
      C (FreeAlgebra.ι ℚ (i, .H) * FreeAlgebra.ι ℚ (i, .E) - FreeAlgebra.ι ℚ (i, .E) *
        FreeAlgebra.ι ℚ (i, .H) - 2 * FreeAlgebra.ι ℚ (i, .E)) by
      simp only [wordGen, map_sub, map_mul, map_ofNat], coeffMat_C, hHE]
    simp
  · rw [show wordGen i .H * wordGen i .F - wordGen i .F * wordGen i .H + 2 * wordGen i .F =
      C (FreeAlgebra.ι ℚ (i, .H) * FreeAlgebra.ι ℚ (i, .F) - FreeAlgebra.ι ℚ (i, .F) *
        FreeAlgebra.ι ℚ (i, .H) + 2 * FreeAlgebra.ι ℚ (i, .F)) by
      simp only [wordGen, map_sub, map_add, map_mul, map_ofNat], coeffMat_C, hHF]
    simp
  · rw [map_sub, coeffMat_cartanQuotient φ i (d i) (hd i) (hH i), ← map_sub,
      show wordGen i .E * wordGen i .F - wordGen i .F * wordGen i .E - wordGen i .H =
      C (FreeAlgebra.ι ℚ (i, .E) * FreeAlgebra.ι ℚ (i, .F) - FreeAlgebra.ι ℚ (i, .F) *
        FreeAlgebra.ι ℚ (i, .E) - FreeAlgebra.ι ℚ (i, .H)) by
      simp only [wordGen, map_sub, map_mul], coeffMat_C, hEF]
    simp
  · rw [show wordGen i g * wordGen j g' - wordGen j g' * wordGen i g =
      C (FreeAlgebra.ι ℚ (i, g) * FreeAlgebra.ι ℚ (j, g') - FreeAlgebra.ι ℚ (j, g') *
        FreeAlgebra.ι ℚ (i, g)) by
      simp only [wordGen, map_sub, map_mul], coeffMat_C, hc i j g g' hij]
    simp

end CoeffMat

open scoped Kronecker

/-- `H = diag(1, -1)`, `E = e₁₂`, `F = e₂₁`: the defining representation of `sl₂`. -/
def sl2Mat : Generator → Matrix (Fin 2) (Fin 2) ℚ
  | .H => Matrix.diagonal ![1, -1]
  | .E => !![0, 1; 0, 0]
  | .F => !![0, 0; 1, 0]

theorem sl2Mat_HE : sl2Mat .H * sl2Mat .E - sl2Mat .E * sl2Mat .H - 2 * sl2Mat .E = 0 := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, two_mul,
    Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> simp [sl2Mat]

theorem sl2Mat_HF : sl2Mat .H * sl2Mat .F - sl2Mat .F * sl2Mat .H + 2 * sl2Mat .F = 0 := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, two_mul,
    Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> simp [sl2Mat]

theorem sl2Mat_EF : sl2Mat .E * sl2Mat .F - sl2Mat .F * sl2Mat .E - sl2Mat .H = 0 := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> simp [sl2Mat]

/-- `B_1 → M_2(ℚ)`, the defining representation on generators. -/
def phi1 : Words 1 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ := FreeAlgebra.lift ℚ fun p => sl2Mat p.2

theorem relations_phi1 : ∀ r ∈ relations 1, coeffMat phi1 r = 0 :=
  coeffMat_relations phi1 (fun _ => ![1, -1])
    (fun _ x => by fin_cases x <;> simp)
    (fun _ => by simp [phi1, sl2Mat])
    (fun _ => by simpa [phi1, map_sub, map_mul, map_ofNat] using sl2Mat_HE)
    (fun _ => by simpa [phi1, map_sub, map_add, map_mul, map_ofNat] using sl2Mat_HF)
    (fun _ => by simpa [phi1, map_sub, map_mul] using sl2Mat_EF)
    (fun i j _ _ h => absurd (Subsingleton.elim i j) h)

/-- `U_h → End(ℚ[[h]]²)`, the action on `V₁`. -/
def rho1 : Uh →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ (Fin 2 → ℚ⟦X⟧) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧ ≃ₐ[ℚ⟦X⟧] _).toAlgHom.comp
    (liftMat phi1 relations_phi1)

/-- The carrier `ℚ[[h]]²` of `V₁`. -/
abbrev V1 : Type := Fin 2 → ℚ⟦X⟧

instance : Module Uh V1 := Module.compHom (Fin 2 → ℚ⟦X⟧) rho1.toRingHom

instance : IsScalarTower ℚ⟦X⟧ Uh V1 := ⟨fun c x v => by
  change rho1 (c • x) v = c • rho1 x v
  rw [map_smul, LinearMap.smul_apply]⟩

theorem gen_smul_V1 (g : Generator) (v : V1) :
    (gen 0 g : Uh) • v = ((sl2Mat g).map C).mulVec v := by
  change Matrix.toLin' (liftMat phi1 relations_phi1 (gen 0 g)) v = _
  rw [liftMat_gen, Matrix.toLin'_apply]
  simp [phi1]

/-- The two-dimensional irreducible representation `V₁ = ℚ[[h]]²` of `U_h(sl₂)`
(`H = diag(1, -1)`, `E = e₁₂`, `F = e₂₁`; habiro-unified-wrt §5.1, the case `n = 1`). -/
abbrev repV1 : FinRep.{0} := ⟨V1⟩

/-- The highest weight vector `v₀¹ = (1, 0)` of `V₁`, of weight `1` (habiro-unified-wrt §5.1,
eqs. 5.1–5.3 with `n = 1`). -/
def hwvV1 : HighestWeightVector repV1 1 where
  vec := (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧)
  E_smul := by
    change (gen 0 .E : Uh) • (Pi.single 0 1 : V1) = 0
    rw [gen_smul_V1]
    ext j
    fin_cases j <;> simp [sl2Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  H_smul := by
    change (gen 0 .H : Uh) • (Pi.single 0 1 : V1) = ((1 : ℕ) : ℚ⟦X⟧) • (Pi.single 0 1 : V1)
    rw [gen_smul_V1]
    ext j
    fin_cases j <;> simp [sl2Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  span_eq := by
    refine eq_top_iff.2 fun (v : V1) _ => ?_
    have hF : (gen 0 .F : Uh) • (Pi.single 0 1 : V1) = (Pi.single 1 1 : V1) := by
      rw [gen_smul_V1]
      ext j
      fin_cases j <;> simp [sl2Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv : (v : V1) = (algebraMap ℚ⟦X⟧ Uh ((v : V1) 0)) • (Pi.single 0 1 : V1) +
        (algebraMap ℚ⟦X⟧ Uh ((v : V1) 1) * gen 0 .F) • (Pi.single 0 1 : V1) := by
      rw [mul_smul, hF, algebraMap_smul, algebraMap_smul]
      ext j
      fin_cases j <;> simp
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

/-- Degenerate, not a model: `n = 0` (no factor, no law), `U_h^{⊗̂ 0} = ℚ[[h]]` acting on itself by
multiplication. The genuine case `n = 1` contains the antipode of `U_h` as an anti-algebra map
(factor `1` acts by right multiplication by `S(g)`); its existence is the unproved stated result
`QuantumSl2.nonempty_hopfStructure`. -/
def tensorBimoduleZero : TensorBimodule 0 where
  act := Algebra.lmul ℚ⟦X⟧ (TensorPower 0)
  act_left i := i.elim0
  act_right i := i.elim0

end QT.Witnesses.RepresentationTheory.QuantumGroup.SlTwo.Representation

end

