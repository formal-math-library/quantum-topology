/-
Tests for tensor products, duals and homomorphisms of weight modules of quantum `sl₂`.
-/
import Canon.Published3.QuantumSl2.TensorProduct
import Canon.Lemmas.Links3.QuantumSl2.WeightRep
import Canon.Lemmas.QuantumSl2.FourthRootModule
import Canon.Lemmas.QuantumSl2.TensorVector

/-!
# Tests

* The tensor product: its weights; the action of `E` and `F` on `V ⊗ V` for the fundamental module
  `V`; it is the tensor product of representations of the Hopf algebra `U_q(sl₂)`; the exchange of
  the two factors is no homomorphism.
* The dual: its weights; the action of `E` and `F` on the dual of `V`; it is the dual
  representation of the Hopf algebra; the pairing with the module; `V` is its own dual; a
  one-dimensional module that is not its own dual.
* Homomorphisms: they are the morphisms of the category of weight modules and, when `q` is not a
  root of unity, the homomorphisms of representations; the endomorphisms of `V` are the scalars;
  matrices that are no homomorphisms.
-/

namespace Published3.QuantumSl2.TensorProductSanity

open CategoryTheory MonoidalCategory _root_.QuantumSl2 QuantumGroup

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The weights of a tensor product are the sums of the weights. -/
theorem tensorProduct_wt (X Y : WeightModuleB q) (i : X.ι) (j : Y.ι) :
    (tensorProduct X Y).wt (i, j) = X.wt i + Y.wt j :=
  rfl

/-- The action of `E` on `V ⊗ V`: `E (v₁ ⊗ v₁) = q⁻¹ v₀ ⊗ v₁ + v₁ ⊗ v₀`,
`E (v₀ ⊗ v₁) = v₀ ⊗ v₀`, `E (v₁ ⊗ v₀) = q v₀ ⊗ v₀` and `E (v₀ ⊗ v₀) = 0`. -/
theorem tensorProduct_std_E (v : (tensorProduct (stdModule q) (stdModule q)).ι → k) :
    (tensorProduct (stdModule q) (stdModule q)).E.mulVec v ((0 : Fin 2), (0 : Fin 2)) =
        v ((0 : Fin 2), (1 : Fin 2)) + q * v ((1 : Fin 2), (0 : Fin 2)) ∧
      (tensorProduct (stdModule q) (stdModule q)).E.mulVec v ((0 : Fin 2), (1 : Fin 2)) =
        (q : k)⁻¹ * v ((1 : Fin 2), (1 : Fin 2)) ∧
      (tensorProduct (stdModule q) (stdModule q)).E.mulVec v ((1 : Fin 2), (0 : Fin 2)) =
        v ((1 : Fin 2), (1 : Fin 2)) ∧
      (tensorProduct (stdModule q) (stdModule q)).E.mulVec v ((1 : Fin 2), (1 : Fin 2)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (WeightModuleB.std_coprod_E_mulVec_zero _ _ v _).trans ?_
    rw [stdModule_E_mulVec_zero, add_comm]
    congr 2
    simp [stdModule_wt_zero]
  · refine (WeightModuleB.std_coprod_E_mulVec_zero _ _ v _).trans ?_
    rw [stdModule_E_mulVec_one, add_zero]
    congr 1
    simp [stdModule_wt_one]
  · refine (WeightModuleB.std_coprod_E_mulVec_one _ _ v _).trans ?_
    rw [stdModule_E_mulVec_zero]
  · refine (WeightModuleB.std_coprod_E_mulVec_one _ _ v _).trans ?_
    rw [stdModule_E_mulVec_one]

/-- The action of `F` on `V ⊗ V`: `F (v₀ ⊗ v₀) = v₁ ⊗ v₀ + q⁻¹ v₀ ⊗ v₁`,
`F (v₀ ⊗ v₁) = v₁ ⊗ v₁`, `F (v₁ ⊗ v₀) = q v₁ ⊗ v₁` and `F (v₁ ⊗ v₁) = 0`. -/
theorem tensorProduct_std_F (v : (tensorProduct (stdModule q) (stdModule q)).ι → k) :
    (tensorProduct (stdModule q) (stdModule q)).F.mulVec v ((0 : Fin 2), (0 : Fin 2)) = 0 ∧
      (tensorProduct (stdModule q) (stdModule q)).F.mulVec v ((0 : Fin 2), (1 : Fin 2)) =
        (q : k)⁻¹ * v ((0 : Fin 2), (0 : Fin 2)) ∧
      (tensorProduct (stdModule q) (stdModule q)).F.mulVec v ((1 : Fin 2), (0 : Fin 2)) =
        v ((0 : Fin 2), (0 : Fin 2)) ∧
      (tensorProduct (stdModule q) (stdModule q)).F.mulVec v ((1 : Fin 2), (1 : Fin 2)) =
        v ((0 : Fin 2), (1 : Fin 2)) + q * v ((1 : Fin 2), (0 : Fin 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (WeightModuleB.std_coprod_F_mulVec_zero _ v _).trans ?_
    rw [stdModule_F_mulVec_zero, mul_zero]
  · refine (WeightModuleB.std_coprod_F_mulVec_zero _ v _).trans ?_
    rw [stdModule_F_mulVec_one, Units.val_inv_eq_inv_val]
  · refine (WeightModuleB.std_coprod_F_mulVec_one _ v _).trans ?_
    rw [stdModule_F_mulVec_zero, mul_zero, add_zero]
  · refine (WeightModuleB.std_coprod_F_mulVec_one _ v _).trans ?_
    rw [stdModule_F_mulVec_one]

/-- The tensor product of weight modules is the tensor product of the representations of the Hopf
algebra `U_q(sl₂)` on them. -/
theorem isRepHom_tensorProduct (hq : (q : k) - (q : k)⁻¹ ≠ 0) (X Y : WeightModuleB q) :
    Hopf.IsRepHom (Hopf.tensorRep (weightRep hq X) (weightRep hq Y))
      (weightRep hq (tensorProduct X Y)) (tensorEquivFun X Y).toLinearMap :=
  isRepHom_tensorEquivFun hq X Y

/-- The dual of a weight module is the dual of the representation of the Hopf algebra `U_q(sl₂)`
on it. -/
theorem isRepHom_dual (hq : (q : k) - (q : k)⁻¹ ≠ 0) (X : WeightModuleB q) :
    Hopf.IsRepHom (Hopf.dualRep (weightRep hq X)) (weightRep hq (dual X))
      (dualEquivFun X).toLinearMap :=
  isRepHom_dualEquivFun hq X

/-- The weights of the dual are the negatives of the weights. -/
theorem dual_wt (X : WeightModuleB q) (i : X.ι) : (dual X).wt i = -X.wt i :=
  rfl

/-- On the dual of the fundamental module, `E v⁰ = -q v¹`, `E v¹ = 0`, `F v⁰ = 0` and
`F v¹ = -q⁻¹ v⁰`. -/
theorem dual_stdModule :
    (dual (stdModule q)).E = !![0, 0; -(q : k), 0] ∧
      (dual (stdModule q)).F = !![0, -(q : k)⁻¹; 0, 0] := by
  constructor
  · change -((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) *
      Matrix.diagonal fun i : Fin 2 => ((q ^ (-(![1, -1] i : ℤ)) : kˣ) : k)).transpose = _
    ext i j
    rw [Matrix.neg_apply, Matrix.transpose_apply, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp
  · change -((Matrix.diagonal fun i : Fin 2 => ((q ^ ((![1, -1] i : ℤ)) : kˣ) : k)) *
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k)).transpose = _
    ext i j
    rw [Matrix.neg_apply, Matrix.transpose_apply, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp

/-- The pairing `eⁱ ⊗ eⱼ ↦ δᵢⱼ` of the dual of a weight module with the module is a homomorphism to
the unit module. -/
theorem isHom_pairing (X : WeightModuleB q) :
    IsHom (tensorProduct (dual X) X) (𝟙_ (WeightModuleB q))
      (Matrix.of fun (_ : Unit) (p : X.ι × X.ι) => if p.1 = p.2 then 1 else 0) :=
  WeightModuleB.pairingMatrix_transpose_mem_homSubmodule X

/-- The fundamental module is isomorphic to its dual. -/
theorem nonempty_dual_stdModule_iso : Nonempty (dual (stdModule q) ≅ stdModule q) :=
  ⟨rightDualIso (WeightModuleB.exactPairing _) (stdModuleExactPairing q)⟩

/-- The one-dimensional module of weight `2` at `q = i` is not isomorphic to its dual, which has
weight `-2`. -/
theorem isEmpty_dual_fourthRootModule_iso : IsEmpty (dual fourthRootModule ≅ fourthRootModule) := by
  refine ⟨fun e => ?_⟩
  have h0 : e.hom = 0 := by
    refine WeightModuleB.hom_ext (Matrix.ext fun i j => ?_)
    by_contra h
    have h2 : (2 : ℤ) = -2 := WeightModuleB.hom_wt e.hom h
    exact absurd h2 (by decide)
  have h1 : 𝟙 (dual fourthRootModule) = 0 := by rw [← e.hom_inv_id, h0, Limits.zero_comp]
  exact one_ne_zero (congrFun (congrFun (congrArg Subtype.val h1) ()) ())

/-- Homomorphisms are the matrices of the morphisms of the category of weight modules. -/
theorem isHom_iff_exists_hom (X Y : WeightModuleB q) (f : Matrix Y.ι X.ι k) :
    IsHom X Y f ↔ ∃ φ : X ⟶ Y, φ.1 = f :=
  ⟨fun h => ⟨⟨f, h⟩, rfl⟩, fun ⟨φ, hφ⟩ => hφ ▸ φ.2⟩

/-- When `q` is not a root of unity, the homomorphisms of weight modules are the linear maps that
commute with the action of the whole quantum group. -/
theorem isHom_iff_isRepHom (hq : (q : k) - (q : k)⁻¹ ≠ 0) (hroot : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1)
    (X Y : WeightModuleB q) (f : Matrix Y.ι X.ι k) :
    IsHom X Y f ↔ Hopf.IsRepHom (weightRep hq X) (weightRep hq Y) (Matrix.toLin' f) := by
  rw [isRepHom_toLin'_iff]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, WeightModuleB.hom_mul_K (⟨f, h⟩ : X ⟶ Y)⟩
  · rintro ⟨hE, hF, hK⟩
    refine ⟨hE, hF, fun i j hij => ?_⟩
    have h := congrFun (congrFun hK i) j
    rw [WeightModuleB.K, WeightModuleB.K, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h
    have h' : q ^ X.wt j = q ^ Y.wt i := Units.ext (mul_right_cancel₀ hij h)
    by_contra hne
    refine hroot (X.wt j - Y.wt i) (sub_ne_zero.mpr (Ne.symm hne)) ?_
    rw [zpow_sub, h', mul_inv_cancel]

/-- The endomorphisms of the fundamental module are the scalar matrices. -/
theorem isHom_stdModule_iff (f : Matrix (stdModule q).ι (stdModule q).ι k) :
    IsHom (stdModule q) (stdModule q) f ↔ ∃ c : k, f = c • 1 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := WeightModuleB.end_stdModule (⟨f, h⟩ : stdModule q ⟶ stdModule q)
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨c, rfl⟩
    exact (c • 𝟙 (stdModule q)).2

/-- The exchange `v ⊗ w ↦ w ⊗ v` of the two factors of `V ⊗ V` is a homomorphism only for `q = 1`:
the coproduct is not symmetric. -/
theorem isHom_swap_iff :
    IsHom (tensorProduct (stdModule q) (stdModule q)) (tensorProduct (stdModule q) (stdModule q))
      ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k).submatrix id (Equiv.prodComm _ _)) ↔
        q = 1 := by
  let E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := (stdModule q ⊗ stdModule q).E
  let F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := (stdModule q ⊗ stdModule q).F
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k).submatrix id (Equiv.prodComm _ _)
  have key : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k,
      P * M = M * P ↔ ∀ a b c d, M (b, a) (c, d) = M (a, b) (d, c) := by
    intro M
    rw [submatrix_one_mul, mul_submatrix_one, ← Matrix.ext_iff]
    exact ⟨fun h a b c d => h (a, b) (c, d), fun h p r => h p.1 p.2 r.1 r.2⟩
  have hE : ∀ a b c d : Fin 2, E (a, b) (c, d) = _ := WeightModuleB.tensorSq_E_apply q
  have hF : ∀ a b c d : Fin 2, F (a, b) (c, d) = _ := WeightModuleB.tensorSq_F_apply q
  constructor
  · intro h
    have h1 := (hE 0 0 1 0).symm.trans (((key E).mp h.1 0 0 1 0).trans (hE 0 0 0 1))
    exact Units.ext (by simpa using h1)
  · rintro rfl
    refine ⟨(key E).mpr fun a b c d => (hE b a c d).trans (Eq.trans ?_ (hE a b d c).symm),
      (key F).mpr fun a b c d => (hF b a c d).trans (Eq.trans ?_ (hF a b d c).symm),
      fun p r hpr => ?_⟩
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
    · obtain rfl : p = r.swap := by
        by_contra hne
        exact hpr (Matrix.one_apply_ne hne)
      exact add_comm _ _

/-- At `q = i` the identity of a line is no homomorphism from the module of weight `0` to the one
of weight `4`, although it commutes with `E`, `F` and `K`. -/
theorem exists_not_isHom :
    ∃ (q : ℂˣ) (X Y : WeightModuleB q) (f : Matrix Y.ι X.ι ℂ),
      f * X.E = Y.E * f ∧ f * X.F = Y.F * f ∧ f * X.K = Y.K * f ∧ ¬ IsHom X Y f := by
  have h4 : qInt (Units.mk0 Complex.I Complex.I_ne_zero) 4 = 0 := by
    have h := sub_inv_mul_qInt (Units.mk0 Complex.I Complex.I_ne_zero) 4
    simpa using h
  refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, 𝟙_ _,
    { ι := Unit
      wt := fun _ => 4
      E := 0
      F := 0
      E_wt := fun _ _ h => absurd rfl h
      F_wt := fun _ _ h => absurd rfl h
      comm := by
        ext i j
        simp [h4] }, (1 : Matrix Unit Unit ℂ), ?_, ?_, ?_, fun h => ?_⟩
  · exact (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm
  · exact (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm
  · have hq : (((Units.mk0 Complex.I Complex.I_ne_zero) ^ (0 : ℤ) : ℂˣ) : ℂ) =
        ((Units.mk0 Complex.I Complex.I_ne_zero) ^ (4 : ℤ) : ℂˣ) := by
      simp [zpow_ofNat]
    exact (Matrix.one_mul _).trans
      ((congrArg Matrix.diagonal (funext fun _ => hq)).trans (Matrix.mul_one _).symm)
  · have h0 : (4 : ℤ) = 0 := h.2.2 () () one_ne_zero
    exact absurd h0 (by decide)

end Published3.QuantumSl2.TensorProductSanity
