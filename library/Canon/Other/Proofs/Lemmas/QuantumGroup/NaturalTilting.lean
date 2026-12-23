import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleRankOne
import Canon.Other.Proofs.QuantumGroup.Tilting
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The natural module of quantum `sl₂` is tilting

It is the Weyl module of weight one and its own contragredient, at every parameter.
-/

noncomputable section

open scoped Matrix

namespace Canon

open QuantumGroup

/-- The invariant form of the natural representation intertwines transpose and antipode. -/
lemma naturalRepresentation_transpose_mul
    (u : GenericQuantumGroup (CartanDatum.typeA 1)) :
    (naturalRepresentation u)ᵀ * !![0, -((qVar : (RatFunc ℚ)ˣ) : RatFunc ℚ); 1, 0] =
      !![0, -((qVar : (RatFunc ℚ)ˣ) : RatFunc ℚ); 1, 0] *
        naturalRepresentation (HopfAlgebra.antipode (RatFunc ℚ) u) := by
  induction u using QuantumGroup.induction_generators with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one, HopfAlgebra.antipode_one]
  | E i =>
    rw [antipode_E, map_neg, map_mul, naturalRepresentation_E, naturalRepresentation_K]
    fin_cases i
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [naturalK, Matrix.mul_apply, CartanDatum.rootLattice]
  | F i =>
    rw [antipode_F, map_neg, map_mul, Ki_eq, naturalRepresentation_F, naturalRepresentation_K]
    fin_cases i
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [naturalK, Matrix.mul_apply, CartanDatum.rootLattice, RatFunc.X_ne_zero]
  | K γ =>
    rw [antipode_K, naturalRepresentation_K, naturalRepresentation_K]
    ext a b; fin_cases a <;> fin_cases b <;> simp [naturalK, Matrix.mul_apply, mul_comm]
  | mul a b ha hb =>
    rw [map_mul, Matrix.transpose_mul, Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hb,
      Matrix.mul_assoc, HopfAlgebra.antipode_mul_antidistrib, map_mul]
  | add a b ha hb => rw [map_add, Matrix.transpose_add, add_mul, ha, hb, map_add, map_add, mul_add]

namespace NaturalModule

open LusztigSpecialisation

variable {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

attribute [local instance] naturalModule naturalScalarTower

lemma naturalSpecialisation_transpose_mul
    (a : LusztigSpecialisation (CartanDatum.typeA 1) ζ) :
    (naturalSpecialisation ζ a)ᵀ * !![0, -(ζ : k); 1, 0] =
      !![0, -(ζ : k); 1, 0] * naturalSpecialisation ζ (HopfAlgebra.antipode k a) := by
  have ha : a ∈ Submodule.span k (Set.range (ofForm _ ζ)) := by
    rw [span_range_ofForm]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    have h : (naturalFormMatrix u)ᵀ * !![0, -LaurentPolynomial.T 1; 1, 0] =
        !![0, -LaurentPolynomial.T 1; 1, 0] *
          naturalFormMatrix (HopfAlgebra.antipode (LaurentPolynomial ℚ) u) := by
      refine laurentMatrixHom_injective ?_
      have hJ : laurentMatrixHom !![0, -LaurentPolynomial.T 1; 1, 0] =
          !![0, -((qVar : (RatFunc ℚ)ˣ) : RatFunc ℚ); 1, 0] := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [laurentMatrixHom]
      rw [map_mul, map_mul, hJ, laurentMatrixHom_naturalFormMatrix, lusztigForm.coe_antipode,
        ← naturalRepresentation_transpose_mul, ← laurentMatrixHom_naturalFormMatrix]
      congr 1
    have h' := congrArg (evalLaurent ζ).mapMatrix h
    rw [map_mul, map_mul] at h'
    rw [antipode_ofForm, naturalSpecialisation_ofForm, naturalSpecialisation_ofForm]
    have hJ : (evalLaurent ζ).mapMatrix !![0, -LaurentPolynomial.T 1; 1, 0] =
        !![0, -(ζ : k); 1, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [hJ] at h'
    simpa [Matrix.transpose_map] using h'
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, Matrix.transpose_add, add_mul, ha, hb, map_add, map_add,
        mul_add]
  | smul c a _ ha => rw [map_smul, Matrix.transpose_smul, Matrix.smul_mul, ha, map_smul, map_smul,
        Matrix.mul_smul]

/-- The natural module is its own contragredient, through its invariant form. -/
lemma isContragredientOf_natural :
    IsContragredientOf k (LusztigSpecialisation (CartanDatum.typeA 1) ζ) (Fin 2 → k)
      (Fin 2 → k) := by
  let f : (Fin 2 → k) →ₗ[k] Module.Dual k (Fin 2 → k) :=
      Matrix.toLinearMap₂' k (!![0, -(ζ : k); 1, 0] : Matrix (Fin 2) (Fin 2) k)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    have h0 := LinearMap.congr_fun hx vPos
    have h1 := LinearMap.congr_fun hx vNeg
    simp [f, Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, vPos, vNeg] at h0 h1
    funext j; fin_cases j
    · simpa using h1
    · simpa using h0
  refine ⟨LinearMap.linearEquivOfInjective f hf (by rw [Subspace.dual_finrank_eq]), fun h x w => ?_⟩
  change f (h • x) w = f x (HopfAlgebra.antipode k h • w)
  simp only [f, Matrix.toLinearMap₂'_apply', smul_eq]
  rw [Matrix.mulVec_mulVec, ← naturalSpecialisation_transpose_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

lemma exists_equiv_weylModule :
    Nonempty (WeylModule (CartanDatum.typeA 1) ζ (fun _ => 1) ≃ₗ[LusztigSpecialisation
      (CartanDatum.typeA 1) ζ] (Fin 2 → k)) := by
  let g := LinearMap.toSpanSingleton (LusztigSpecialisation (CartanDatum.typeA 1) ζ)
      (Fin 2 → k) vPos
  have hker : weylIdeal (CartanDatum.typeA 1) ζ (fun _ => 1) ≤ LinearMap.ker g := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    have h0 : (naturalRepresentation (u : GenericQuantumGroup (CartanDatum.typeA 1))).mulVec
        ![1, 0] = 0 := by
      have hu' : (u : GenericQuantumGroup (CartanDatum.typeA 1)) ∈
          highestWeightIdeal (CartanDatum.typeA 1) (fun _ => 1) := hu
      generalize (u : GenericQuantumGroup (CartanDatum.typeA 1)) = x at hu'
      induction hu' using Submodule.span_induction with
      | mem g hg =>
        rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
        · funext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct]
        · fin_cases i
          rw [map_sub, AlgHom.commutes, Ki_eq, naturalRepresentation_K]
          funext r
          fin_cases r <;>
            simp [Matrix.mulVec, dotProduct, naturalK, CartanDatum.rootLattice,
              CartanDatum.typeA, Matrix.algebraMap_matrix_apply]
        · funext r
          fin_cases r <;> simp [pow_two, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, Matrix.add_mulVec, ha, hb, add_zero]
      | smul c a _ ha => rw [smul_eq_mul, map_mul, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]
    change ofForm _ ζ u • (vPos : Fin 2 → k) = 0
    rw [smul_eq, naturalSpecialisation_ofForm]
    funext r
    have := congrFun h0 r
    rw [← laurentMatrixHom_naturalFormMatrix] at this
    simp [laurentMatrixHom, Matrix.mulVec, dotProduct] at this
    rw [← map_zero rationalLaurentHom, rationalLaurentHom_injective.eq_iff] at this
    simp [Matrix.mulVec, dotProduct, vPos, this]
  let φ : WeylModule (CartanDatum.typeA 1) ζ (fun _ => 1) →ₗ[LusztigSpecialisation
      (CartanDatum.typeA 1) ζ] (Fin 2 → k) := Submodule.liftQ _ g hker
  have hφ : ∀ a, φ (WeylModule.mk _ _ _ a) = a • vPos := fun a => rfl
  have hsurj : Function.Surjective (φ.restrictScalars k) := fun x => by
    refine ⟨x 0 • WeylModule.mk _ _ _ 1 + x 1 •
      WeylModule.mk _ _ _ (ofForm _ ζ (lusztigForm.dividedF _ 0 1)), ?_⟩
    rw [map_add, map_smul, map_smul, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, hφ, hφ, one_smul, action_F ζ rfl, if_neg one_ne_zero,
      if_pos rfl]
    funext j; fin_cases j <;> simp
  have : Module.Finite k (WeylModule (CartanDatum.typeA 1) ζ fun _ => 1) :=
    finite_weylModule (D := CartanDatum.typeA 1) ζ (0 : Fin 1)
  exact ⟨LinearEquiv.ofBijective φ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_weylModule ζ (0 : Fin 1), Module.finrank_fin_fun])).2 hsurj, hsurj⟩⟩

/-- The natural module is tilting. -/
theorem isTilting_natural : IsTilting (CartanDatum.typeA 1) ζ (Fin 2 → k) := by
  obtain ⟨w⟩ := exists_equiv_weylModule ζ
  obtain ⟨e, he⟩ := isContragredientOf_natural ζ
  let q := (Submodule.quotEquivOfEqBot
    ((⊥ : Submodule (LusztigSpecialisation (CartanDatum.typeA 1) ζ) (Fin 2 → k)).submoduleOf ⊤)
    (by simp [Submodule.submoduleOf])).trans Submodule.topEquiv
  have hq : IsContragredientOf k (LusztigSpecialisation (CartanDatum.typeA 1) ζ)
      (↥(⊤ : Submodule (LusztigSpecialisation (CartanDatum.typeA 1) ζ) (Fin 2 → k)) ⧸
        (⊥ : Submodule (LusztigSpecialisation (CartanDatum.typeA 1) ζ) (Fin 2 → k)).submoduleOf ⊤)
      (WeylModule (CartanDatum.typeA 1) ζ fun _ => 1) := by
    refine ⟨((q.restrictScalars k).trans e).trans (w.restrictScalars k).dualMap, fun h x y => ?_⟩
    show e (q (h • x)) (w y) = e (q x) (w (HopfAlgebra.antipode k h • y))
    rw [LinearEquiv.map_smul q, he, LinearEquiv.map_smul w]
  refine ⟨⟨1, ![⊥, ⊤], rfl, rfl, fun j => ?_⟩, ⟨1, ![⊥, ⊤], rfl, rfl, fun j => ?_⟩⟩ <;>
    fin_cases j <;> refine ⟨bot_le, fun _ => 1, ?_⟩
  · exact ⟨q.trans w.symm⟩
  · exact hq

/-- The Weyl module of weight one is tilting. -/
theorem isTilting_weylModule_one :
    IsTilting (CartanDatum.typeA 1) ζ (WeylModule (CartanDatum.typeA 1) ζ fun _ => 1) := by
  obtain ⟨w⟩ := exists_equiv_weylModule ζ
  obtain ⟨e, he⟩ := isContragredientOf_natural ζ
  let q := (Submodule.quotEquivOfEqBot
    ((⊥ : Submodule (LusztigSpecialisation (CartanDatum.typeA 1) ζ)
      (WeylModule (CartanDatum.typeA 1) ζ fun _ => 1)).submoduleOf ⊤)
    (by simp [Submodule.submoduleOf])).trans Submodule.topEquiv
  have hq : IsContragredientOf k (LusztigSpecialisation (CartanDatum.typeA 1) ζ)
      (↥(⊤ : Submodule (LusztigSpecialisation (CartanDatum.typeA 1) ζ)
          (WeylModule (CartanDatum.typeA 1) ζ fun _ => 1)) ⧸
        (⊥ : Submodule (LusztigSpecialisation (CartanDatum.typeA 1) ζ)
          (WeylModule (CartanDatum.typeA 1) ζ fun _ => 1)).submoduleOf ⊤)
      (WeylModule (CartanDatum.typeA 1) ζ fun _ => 1) := by
    refine ⟨(((q.trans w).restrictScalars k).trans e).trans (w.restrictScalars k).dualMap,
      fun h x y => ?_⟩
    show e (w (q (h • x))) (w y) = e (w (q x)) (w (HopfAlgebra.antipode k h • y))
    rw [LinearEquiv.map_smul q, LinearEquiv.map_smul w, he, LinearEquiv.map_smul w]
  refine ⟨⟨1, ![⊥, ⊤], rfl, rfl, fun j => ?_⟩, ⟨1, ![⊥, ⊤], rfl, rfl, fun j => ?_⟩⟩ <;>
    fin_cases j <;> refine ⟨bot_le, fun _ => 1, ?_⟩
  · exact ⟨q⟩
  · exact hq

end NaturalModule

end Canon
