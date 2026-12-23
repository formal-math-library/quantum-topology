/-
Tests for isomorphisms of quasitriangular topological Hopf algebras.
-/
import Canon.Published3.Hadic.QuasitriangularIso
import Canon.Hadic.Antipode.Sanity
import Canon.Hadic.ModuleCategory.Sanity
import Canon.QuantumGroup.UhMultiplicativeRMatrix.Sanity
import Canon.Lemmas.Hadic.ClosureLift
import Canon.Lemmas.Hadic.Transport
import Canon.Lemmas.QuantumGroup.PBW.Rescaling

/-!
# Tests for `Published3.IsQuasitriangularIso`

The identity is an isomorphism, and inverses and composites of isomorphisms are isomorphisms.  An
isomorphism carries the laws of a quasitriangular Hopf algebra from one side to the other, and it
respects the antipodes.  The identity of the algebra `A` is an isomorphism from `(A, R)` to
`(A, R')` only if `R = R'`.

The example is the quantum group `U_h(𝔤)` with Drinfeld's universal R-matrix: for units `c_i` of the
ground field, `E_i ↦ c_i E_i`, `F_i ↦ c_i⁻¹ F_i`, `H_i ↦ H_i` is an automorphism of this
quasitriangular Hopf algebra.
-/

namespace Published3.QuasitriangularIsoSanity

open PowerSeries Hadic QuantumGroup
open scoped TensorProduct

section General

variable {k : Type*} [CommRing k] {A B C : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] [Ring C] [Algebra k⟦X⟧ C]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {R : completedTensor k A A}
  {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B} {ε' : B →ₐ[k⟦X⟧] k⟦X⟧} {R' : completedTensor k B B}
  {Δ'' : C →ₐ[k⟦X⟧] completedTensor k C C} {ε'' : C →ₐ[k⟦X⟧] k⟦X⟧} {R'' : completedTensor k C C}

/-- The identity is an isomorphism from `(A, Δ, ε, R)` to `(A, Δ₁, ε₁, R₁)` exactly when these are
the same data. -/
theorem isQuasitriangularIso_refl_iff {Δ₁ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε₁ : A →ₐ[k⟦X⟧] k⟦X⟧} {R₁ : completedTensor k A A} :
    IsQuasitriangularIso k Δ ε R Δ₁ ε₁ R₁ AlgEquiv.refl ↔ Δ = Δ₁ ∧ ε = ε₁ ∧ R = R₁ := by
  have h : ∀ z : completedTensor k A A, completedTensorMap k (AlgEquiv.refl : A ≃ₐ[k⟦X⟧] A).toAlgHom
      (AlgEquiv.refl : A ≃ₐ[k⟦X⟧] A).toAlgHom z = z := fun z =>
    AlgHom.congr_fun (completedTensorMap_id k) z
  refine ⟨fun H => ⟨AlgHom.ext fun x => ?_, AlgHom.ext fun x => (H.map_counit x).symm, ?_⟩, ?_⟩
  · exact (h _).symm.trans (H.map_comul x)
  · exact (h _).symm.trans H.map_rMatrix
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨fun x => h _, fun _ => rfl, h _⟩

/-- A composite of isomorphisms is an isomorphism. -/
theorem isQuasitriangularIso_trans {φ : A ≃ₐ[k⟦X⟧] B} {ψ : B ≃ₐ[k⟦X⟧] C}
    (h : IsQuasitriangularIso k Δ ε R Δ' ε' R' φ)
    (h' : IsQuasitriangularIso k Δ' ε' R' Δ'' ε'' R'' ψ) :
    IsQuasitriangularIso k Δ ε R Δ'' ε'' R'' (φ.trans ψ) := by
  have e : ∀ z : completedTensor k A A, completedTensorMap k (φ.trans ψ).toAlgHom
      (φ.trans ψ).toAlgHom z = completedTensorMap k ψ.toAlgHom ψ.toAlgHom
        (completedTensorMap k φ.toAlgHom φ.toAlgHom z) := fun z =>
    AlgHom.congr_fun (completedTensorMap_comp k ψ.toAlgHom φ.toAlgHom ψ.toAlgHom φ.toAlgHom) z
  refine ⟨fun x => ?_, fun x => (h'.map_counit _).trans (h.map_counit x), ?_⟩
  · rw [e, h.map_comul, h'.map_comul]
    rfl
  · rw [e, h.map_rMatrix, h'.map_rMatrix]

/-- The inverse of an isomorphism is an isomorphism. -/
theorem isQuasitriangularIso_symm {φ : A ≃ₐ[k⟦X⟧] B}
    (h : IsQuasitriangularIso k Δ ε R Δ' ε' R' φ) :
    IsQuasitriangularIso k Δ' ε' R' Δ ε R φ.symm := by
  have e : ∀ z : completedTensor k A A, completedTensorMap k φ.symm.toAlgHom φ.symm.toAlgHom
      (completedTensorMap k φ.toAlgHom φ.toAlgHom z) = z := fun z => by
    rw [← AlgHom.comp_apply, ← completedTensorMap_comp]
    have : φ.symm.toAlgHom.comp φ.toAlgHom = AlgHom.id k⟦X⟧ A :=
      AlgHom.ext fun x => φ.symm_apply_apply x
    rw [this, completedTensorMap_id]
    rfl
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y
    rw [← h.map_comul, e, φ.symm_apply_apply]
  · obtain ⟨x, rfl⟩ := φ.surjective y
    rw [φ.symm_apply_apply, h.map_counit]
  · rw [← h.map_rMatrix, e]

/-- An isomorphism carries the laws of a bialgebra and of a universal R-matrix from `A` to `B`. -/
theorem isBialgebra_and_isUniversalRMatrix {φ : A ≃ₐ[k⟦X⟧] B}
    (h : IsQuasitriangularIso k Δ ε R Δ' ε' R' φ) (hΔ : IsBialgebra k Δ ε)
    (hR : IsUniversalRMatrix k Δ R) : IsBialgebra k Δ' ε' ∧ IsUniversalRMatrix k Δ' R' :=
  ⟨hΔ.of_algEquiv φ h.map_comul h.map_counit, hR.of_algEquiv φ h.map_comul h.map_rMatrix⟩

/-- An isomorphism respects the antipodes. -/
theorem map_antipode [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] {φ : A ≃ₐ[k⟦X⟧] B}
    (h : IsQuasitriangularIso k Δ ε R Δ' ε' R' φ) {S : A →ₗ[k⟦X⟧] A} {S' : B →ₗ[k⟦X⟧] B}
    (hS : IsAntipode k Δ ε S) (hS' : IsAntipode k Δ' ε' S') (x : A) : φ (S x) = S' (φ x) := by
  have h1 : IsAntipode k Δ' ε' (φ.toLinearMap ∘ₗ S ∘ₗ φ.symm.toLinearMap) :=
    hS.of_algEquiv φ h.map_comul h.map_counit fun x => by simp
  have h2 := AntipodeSanity.eq_of_isAntipode h1 hS'
  rw [← h2]
  simp

/-- An algebra map that multiplies `x` by `r` and fixes `u` and `w` multiplies the element
`x ⊗̂ u + w ⊗̂ x` by `r`. -/
theorem completedTensorMap_tmul_add_tmul {f : A →ₐ[k⟦X⟧] A} {x u w : A} {r : k⟦X⟧}
    (hx : f x = r • x) (hu : f u = u) (hw : f w = w) :
    completedTensorMap k f f (tmul k x u + tmul k w x) = r • (tmul k x u + tmul k w x) := by
  rw [map_add, completedTensorMap_tmul, completedTensorMap_tmul, hx, hu, hw, smul_tmul, tmul_smul,
    smul_add]

end General

section Polynomial

open ModuleCategorySanity

/-- Example. The polynomial algebra `ℚ⟦X⟧[T]` with `T` primitive has the universal R-matrices `1`
and `exp (h T ⊗̂ T)`, and no isomorphism leads from the one quasitriangular Hopf algebra to the
other. -/
theorem not_isQuasitriangularIso_one_exp (φ : Polynomial ℚ⟦X⟧ ≃ₐ[ℚ⟦X⟧] Polynomial ℚ⟦X⟧) :
    ¬ IsQuasitriangularIso ℚ (polynomialComul ℚ) (Polynomial.aeval (0 : ℚ⟦X⟧)) 1
      (polynomialComul ℚ) (Polynomial.aeval (0 : ℚ⟦X⟧))
      (Hadic.exp ℚ ((X : ℚ⟦X⟧) • tmul ℚ (Polynomial.X : Polynomial ℚ⟦X⟧) Polynomial.X)) φ := by
  intro h
  have h1 := tensorAction_exp_smul_of_algebraMap ℚ (weightModule ℚ 1) (weightModule ℚ 1)
    (tensorAction_weightModule_tmul_X ℚ 1 1)
  rw [← h.map_rMatrix, map_one, map_one, exp_X_smul_C] at h1
  have h2 := congrArg (fun s => coeff 1 (FormalSeries.toPowerSeries s)) h1
  simp only [map_one, coeff_one, one_ne_zero, if_false, FormalSeries.algebraMap_apply, coeff_map,
    coeff_mk] at h2
  have h3 : (0 : ℚ ⊗[ℚ] ℚ) = (algebraMap ℚ ℚ ((Nat.factorial 1 : ℕ) : ℚ)⁻¹ * (1 * 1) ^ 1) •
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := LinearMap.congr_fun h2 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  have h4 := congrArg (TensorProduct.lid ℚ ℚ) h3
  simp at h4

end Polynomial

section QuantumGroup

variable {I : Type*} (k : Type*) [Field k] [CharZero k] (C : CartanDatum I) (c : I → kˣ)

/-- The algebra map `E_i ↦ c_i E_i`, `F_i ↦ c_i⁻¹ F_i`, `H_i ↦ H_i` of `U_h(𝔤)`. -/
noncomputable def scaleHom : UhB k C 1 →ₐ[k⟦X⟧] UhB k C 1 :=
  UhB.lift k C 1 (fun i => PowerSeries.C (c i : k) • UhB.E k C 1 i)
    (fun i => PowerSeries.C (((c i)⁻¹ : kˣ) : k) • UhB.F k C 1 i) (UhB.H k C 1) <| by
    have hc : ∀ i, PowerSeries.C (c i : k) * PowerSeries.C (((c i)⁻¹ : kˣ) : k) = 1 := fun i => by
      rw [← map_mul, Units.mul_inv, map_one]
    refine UhB.preEval_eq_zero_of_relations _ _ _ (UhB.H_mul_H k C 1) (fun i j => ?_)
      (fun i j => ?_) (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) fun i j hij => ?_
    · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, UhB.H_mul_E_sub, smul_comm]
    · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, UhB.H_mul_F_sub, smul_neg, smul_comm]
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (PowerSeries.C (((c i)⁻¹ : kˣ) : k)), hc,
        one_smul, one_smul, UhB.E_mul_F_sub]
      exact UhB.map_cartan (AlgHom.id k⟦X⟧ (UhB k C 1)) i _
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm, UhB.E_mul_F_of_ne k C 1 hij]
    · rw [qSerre_smul_smul, UhB.qSerre_E k C 1 hij, smul_zero]
    · rw [qSerre_smul_smul, UhB.qSerre_F k C 1 hij, smul_zero]

theorem scaleHom_E (i : I) :
    scaleHom k C c (UhB.E k C 1 i) = PowerSeries.C (c i : k) • UhB.E k C 1 i :=
  UhB.lift_E _ _ _ _ i

theorem scaleHom_F (i : I) :
    scaleHom k C c (UhB.F k C 1 i) = PowerSeries.C (((c i)⁻¹ : kˣ) : k) • UhB.F k C 1 i :=
  UhB.lift_F _ _ _ _ i

theorem scaleHom_H (i : I) : scaleHom k C c (UhB.H k C 1 i) = UhB.H k C 1 i :=
  UhB.lift_H _ _ _ _ i

/-- The map of the `c_i` fixes the elements `K_i`. -/
theorem scaleHom_K (i : I) : scaleHom k C c (UhB.K k C 1 i) = UhB.K k C 1 i := by
  have h := UhB.map_cartan (AlgHom.id k⟦X⟧ (UhB k C 1)) i
  have h' := UhB.map_cartan (scaleHom k C c) i
  rw [UhB.K_val, h', scaleHom, UhB.lift_H, ← AlgHom.id_apply (R := k⟦X⟧) (UhB.cartan k C 1 i _), h]
  rfl

theorem scaleHom_K_inv (i : I) :
    scaleHom k C c (((UhB.K k C 1 i)⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) =
      (((UhB.K k C 1 i)⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) := by
  have h : Units.map (scaleHom k C c : UhB k C 1 →* UhB k C 1) (UhB.K k C 1 i) = UhB.K k C 1 i :=
    Units.ext (scaleHom_K k C c i)
  exact congrArg (fun u : (UhB k C 1)ˣ => ((u⁻¹ : (UhB k C 1)ˣ) : UhB k C 1)) h

/-- The maps of the `c_i` and of the `c_i⁻¹` are inverse to each other. -/
theorem scaleHom_comp_scaleHom_inv :
    (scaleHom k C c).comp (scaleHom k C c⁻¹) = AlgHom.id k⟦X⟧ (UhB k C 1) := by
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · simp only [AlgHom.comp_apply, scaleHom, UhB.lift_E, map_smul, smul_smul, ← map_mul,
      Pi.inv_apply, Units.inv_mul, map_one, one_smul, AlgHom.id_apply]
  · simp only [AlgHom.comp_apply, scaleHom, UhB.lift_F, map_smul, smul_smul, ← map_mul,
      Pi.inv_apply, inv_inv, Units.mul_inv, map_one, one_smul, AlgHom.id_apply]
  · simp only [AlgHom.comp_apply, scaleHom, UhB.lift_H, AlgHom.id_apply]

/-- The automorphism `E_i ↦ c_i E_i`, `F_i ↦ c_i⁻¹ F_i`, `H_i ↦ H_i` of the algebra `U_h(𝔤)`. -/
noncomputable def scaleEquiv : UhB k C 1 ≃ₐ[k⟦X⟧] UhB k C 1 :=
  AlgEquiv.ofAlgHom (scaleHom k C c) (scaleHom k C c⁻¹) (scaleHom_comp_scaleHom_inv k C c)
    (by simpa only [inv_inv] using scaleHom_comp_scaleHom_inv k C c⁻¹)

/-- The map of the `c_i` respects the coproduct. -/
theorem comp_drinfeldJimboComul :
    (completedTensorMap k (scaleHom k C c) (scaleHom k C c)).comp (UhB.drinfeldJimboComul k C 1) =
      (UhB.drinfeldJimboComul k C 1).comp (scaleHom k C c) := by
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · refine (congrArg (completedTensorMap k (scaleHom k C c) (scaleHom k C c))
      (UhB.drinfeldJimboComul_E_eq k C 1 i)).trans ?_
    refine (completedTensorMap_tmul_add_tmul (scaleHom_E k C c i) (scaleHom_K k C c i)
      (map_one _)).trans ?_
    rw [← UhB.drinfeldJimboComul_E_eq, ← map_smul, ← scaleHom_E]
    rfl
  · refine (congrArg (completedTensorMap k (scaleHom k C c) (scaleHom k C c))
      (UhB.drinfeldJimboComul_F_eq k C 1 i)).trans ?_
    refine (completedTensorMap_tmul_add_tmul (scaleHom_F k C c i) (map_one _)
      (scaleHom_K_inv k C c i)).trans ?_
    rw [← UhB.drinfeldJimboComul_F_eq, ← map_smul, ← scaleHom_F]
    rfl
  · refine (congrArg (completedTensorMap k (scaleHom k C c) (scaleHom k C c))
      (UhB.drinfeldJimboComul_H_eq k C 1 i)).trans ?_
    refine (completedTensorMap_tmul_add_tmul (r := 1)
      ((scaleHom_H k C c i).trans (one_smul _ _).symm) (map_one _) (map_one _)).trans ?_
    rw [one_smul, ← UhB.drinfeldJimboComul_H_eq]
    exact congrArg (UhB.drinfeldJimboComul k C 1) (scaleHom_H k C c i).symm

/-- The map of the `c_i` respects the counit. -/
theorem counit_comp_scaleHom : (UhB.counit k C 1).comp (scaleHom k C c) = UhB.counit k C 1 := by
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [AlgHom.comp_apply, scaleHom_E, map_smul, UhB.counit_E, smul_zero]
  · rw [AlgHom.comp_apply, scaleHom_F, map_smul, UhB.counit_F, smul_zero]
  · rw [AlgHom.comp_apply, scaleHom_H]

/-- The map of the `c_i` multiplies a product of the `E_i` by the product of the `c_i`. -/
theorem scaleHom_prod_E (v : List I) : scaleHom k C c (v.map (UhB.E k C 1)).prod =
    PowerSeries.C (((v.map c).prod : kˣ) : k) • (v.map (UhB.E k C 1)).prod := by
  induction v with
  | nil => simp
  | cons i v ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, scaleHom_E, smul_mul_smul_comm, List.map_cons,
      List.prod_cons, Units.val_mul, map_mul]

/-- The map of the `c_i` divides a product of the `F_i` by the product of the `c_i`. -/
theorem scaleHom_prod_F (v : List I) : scaleHom k C c (v.map (UhB.F k C 1)).prod =
    PowerSeries.C ((((v.map c).prod)⁻¹ : kˣ) : k) • (v.map (UhB.F k C 1)).prod := by
  induction v with
  | nil => simp
  | cons i v ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, scaleHom_F, smul_mul_smul_comm, List.map_cons,
      List.prod_cons, mul_inv, Units.val_mul, map_mul]

/-- The map of the `c_i` fixes the tensor product of a product of the `E_i` and a product of the
`F_i` with the same indices. -/
theorem completedTensorMap_tmul_prod {v w : List I} (h : v.Perm w) :
    completedTensorMap k (scaleHom k C c) (scaleHom k C c)
        (tmul k (v.map (UhB.E k C 1)).prod (w.map (UhB.F k C 1)).prod) =
      tmul k (v.map (UhB.E k C 1)).prod (w.map (UhB.F k C 1)).prod := by
  rw [completedTensorMap_tmul, scaleHom_prod_E, scaleHom_prod_F, smul_tmul, tmul_smul, smul_smul,
    ← map_mul, (h.map c).prod_eq, Units.mul_inv, map_one, one_smul]

variable [Fintype I] [DecidableEq I]

/-- The map of the `c_i` fixes the Cartan part of the R-matrix. -/
theorem completedTensorMap_diagonalPart (hC : C.IsFiniteType) :
    completedTensorMap k (scaleHom k C c) (scaleHom k C c) (UhB.diagonalPart k C 1 hC) =
      UhB.diagonalPart k C 1 hC := by
  refine (map_exp k _ ⟨_, mul_smul _ _ _⟩).trans (congrArg (Hadic.exp k) ?_)
  rw [map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, completedTensorMap_tmul, scaleHom_H, scaleHom_H]

/-- Example. The automorphism `E_i ↦ c_i E_i`, `F_i ↦ c_i⁻¹ F_i`, `H_i ↦ H_i` of the quantum group
`U_h(𝔤)` is an automorphism of quasitriangular Hopf algebras: it preserves the coproduct, the counit
and Drinfeld's universal R-matrix. -/
theorem isQuasitriangularIso_scaleEquiv (hC : C.IsFiniteType)
    {R : completedTensor k (UhB k C 1) (UhB k C 1)} (hR : UhB.IsDrinfeldRMatrix k C 1 hC R) :
    IsQuasitriangularIso k (UhB.drinfeldJimboComul k C 1) (UhB.counit k C 1) R
      (UhB.drinfeldJimboComul k C 1) (UhB.counit k C 1) R (scaleEquiv k C c) := by
  have hT : (scaleEquiv k C c).toAlgHom = scaleHom k C c := AlgHom.ext fun _ => rfl
  have hΔ : ∀ x, completedTensorMap k (scaleEquiv k C c).toAlgHom (scaleEquiv k C c).toAlgHom
      (UhB.drinfeldJimboComul k C 1 x) = UhB.drinfeldJimboComul k C 1 (scaleEquiv k C c x) := by
    rw [hT]
    exact fun x => AlgHom.congr_fun (comp_drinfeldJimboComul k C c) x
  refine ⟨hΔ, fun x => AlgHom.congr_fun (counit_comp_scaleHom k C c) x, ?_⟩
  refine (UhB.existsUnique_isDrinfeldRMatrix k C hC).unique ⟨hR.1.of_algEquiv _ hΔ rfl, ?_⟩ hR
  obtain ⟨Θ, hΘ, hΘR⟩ := hR.2
  refine ⟨completedTensorMap k (scaleHom k C c) (scaleHom k C c) Θ, ?_, ?_⟩
  · rw [← map_one (completedTensorMap k (scaleHom k C c) (scaleHom k C c)), ← map_sub]
    refine map_mem_closure_of_mem_closure k
      (completedTensorMap k (scaleHom k C c) (scaleHom k C c)).toLinearMap (fun u hu n => ?_) hΘ
    refine ⟨u, hu, 0, ?_⟩
    rw [smul_zero, sub_eq_zero]
    refine LinearMap.eqOn_span (g := LinearMap.id) ?_ hu
    rintro x ⟨v, w, -, hvw, rfl⟩
    exact completedTensorMap_tmul_prod k C c hvw
  · have h := map_mul (completedTensorMap k (scaleHom k C c) (scaleHom k C c))
      (UhB.diagonalPart k C 1 hC : completedTensor k (UhB k C 1) (UhB k C 1)) Θ
    rw [hT]
    exact (congrArg _ hΘR).trans
      (h.trans (congrArg (· * _) (completedTensorMap_diagonalPart k C c hC)))

end QuantumGroup

end Published3.QuasitriangularIsoSanity
