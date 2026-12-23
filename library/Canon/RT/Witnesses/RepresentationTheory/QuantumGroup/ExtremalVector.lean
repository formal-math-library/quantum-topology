import Canon.RepresentationTheory.QuantumGroup.ExtremalVector

noncomputable section

open QuantumGroup QuantumGroup.DrinfeldJimbo
open scoped Matrix

namespace RT.Witnesses.RepresentationTheory.QuantumGroup.ExtremalVector

/-- The Gram matrix of `sl₂`: `(α, α) = 2`. -/
def gramSl2 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 2

/-- The torus pairing of simply connected `SL₂`: `⟨μ, α⟩ = 2μ` on the weight lattice `ℤ`. -/
def pairSl2 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 2

/-- The simple root `α = 1` in the torus lattice `ℤ` of `SL₂`. -/
def rootSl2 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 1

/-- `U_q(sl₂)` over `ℚ(v)`. -/
abbrev Uq : Type := DrinfeldJimbo ℚ gramSl2 pairSl2 rootSl2

/-- The natural representation on generators: `E ↦ e₁₂`, `F ↦ e₂₁`, `K_μ ↦ diag(v^μ, v^{-μ})`. -/
def natGen : Generator (Fin 1) (Fin 1) → Matrix (Fin 2) (Fin 2) (RatFunc ℚ)
  | .E _ => Matrix.of ![![0, 1], ![0, 0]]
  | .F _ => Matrix.of ![![0, 0], ![1, 0]]
  | .K μ => Matrix.of ![![RatFunc.X ^ μ 0, 0], ![0, RatFunc.X ^ (-μ 0)]]

theorem vecMul_pairSl2 (μ : Fin 1 → ℤ) (i : Fin 1) : (μ ᵥ* pairSl2) i = 2 * μ 0 := by
  simp [Matrix.vecMul, dotProduct, pairSl2, mul_comm]

theorem X_sub_X_inv_ne_zero : (RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹ ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : (RatFunc.X : RatFunc ℚ) * RatFunc.X = 1 := by
    rw [sub_eq_zero] at h
    calc (RatFunc.X : RatFunc ℚ) * RatFunc.X = RatFunc.X * RatFunc.X⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ hX
  have h3 : (Polynomial.X * Polynomial.X : Polynomial ℚ) = 1 := by
    apply RatFunc.algebraMap_injective (K := ℚ)
    simpa [RatFunc.algebraMap_X] using h2
  have h4 := congrArg (fun p : Polynomial ℚ => p.coeff 0) h3
  simp at h4

theorem natGen_rel {x y : FreeAlgebra (RatFunc ℚ) (Generator (Fin 1) (Fin 1))}
    (h : DrinfeldJimbo.Rel ℚ gramSl2 pairSl2 rootSl2 x y) :
    FreeAlgebra.lift (RatFunc ℚ) natGen x = FreeAlgebra.lift (RatFunc ℚ) natGen y := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hne := X_sub_X_inv_ne_zero
  cases h with
  | K_zero =>
    simp only [map_one, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;> simp [natGen]
  | K_add μ ν =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGen, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | rfl | (simp only [← _root_.zpow_neg, ← _root_.zpow_add₀ hX] <;> congr 1 <;> ring)
  | K_E μ i =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, vecMul_pairSl2]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGen, Matrix.mul_apply, Fin.sum_univ_two, ratParam, Units.val_zpow_eq_zpow_val]
    simp only [← _root_.zpow_neg, ← _root_.zpow_add₀ hX]
    congr 1
    ring
  | K_F μ i =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, vecMul_pairSl2]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGen, Matrix.mul_apply, Fin.sum_univ_two, ratParam, Units.val_zpow_eq_zpow_val]
    simp only [← _root_.zpow_neg, ← _root_.zpow_add₀ hX]
    congr 1
    ring
  | E_F i j =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, if_true]
    have hd : natGen (.K (rootSl2 0)) - natGen (.K (-rootSl2 0)) =
          ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹) •
          (natGen (.E 0) * natGen (.F 0) - natGen (.F 0) * natGen (.E 0)) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [natGen, rootSl2]
    have hc : (((ratParam ℚ ^ (gramSl2 0 0 / 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((ratParam ℚ ^ (-(gramSl2 0 0 / 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) =
          RatFunc.X - RatFunc.X⁻¹ := by
      simp [ratParam, gramSl2]
    rw [hd, hc, smul_smul, inv_mul_cancel₀ hne, one_smul]
  | serre_E i j h => exact absurd (Subsingleton.elim i j) h
  | serre_F i j h => exact absurd (Subsingleton.elim i j) h

/-- The natural representation `U_q(sl₂) → End(ℚ(v)²)`. -/
def natRep : Uq →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (Fin 2 → RatFunc ℚ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) (RatFunc ℚ) ≃ₐ[RatFunc ℚ] _).toAlgHom.comp
    (RingQuot.liftAlgHom (RatFunc ℚ)
      ⟨FreeAlgebra.lift (RatFunc ℚ) natGen, fun _ _ h => natGen_rel h⟩)

theorem natRep_gen (g : Generator (Fin 1) (Fin 1)) (v : Fin 2 → RatFunc ℚ) :
    natRep (RingQuot.mkAlgHom (RatFunc ℚ) _ (FreeAlgebra.ι (RatFunc ℚ) g)) v = natGen g *ᵥ v := by
  simp [natRep, Matrix.toLinAlgEquiv'_apply, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The underlying space `ℚ(v)²` of the natural representation `L(1)` of `U_q(sl₂)`. -/
def NatModule : Type := Fin 2 → RatFunc ℚ

instance : AddCommGroup NatModule := inferInstanceAs (AddCommGroup (Fin 2 → RatFunc ℚ))

/-- `U_q(sl₂)` acts on `L(1) = ℚ(v)²` through `natRep`. -/
instance : Module Uq NatModule :=
  Module.compHom (Fin 2 → RatFunc ℚ) natRep.toRingHom

theorem smul_def (u : Uq) (v : NatModule) :
    u • v = (natRep u (v : Fin 2 → RatFunc ℚ) : NatModule) := rfl

/-- The highest weight vector `e₁ ∈ L(1)`. -/
def e₁ : NatModule := ![1, 0]

/-- `e₁ ∈ L(1)` is a highest weight vector of `U_q(sl₂)` of weight `ϖ` (`⟨ϖ, α^∨⟩ = 1`):
`e₁ ≠ 0`, `E e₁ = 0`, `K_α e₁ = v e₁`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
def naturalHighestWeightVector :
    HighestWeightVector ℚ gramSl2 pairSl2 rootSl2 NatModule ![1] where
  vec := e₁
  vec_ne_zero := by
    intro h
    have h0 : (1 : RatFunc ℚ) = 0 := congrFun h 0
    exact one_ne_zero h0
  E_smul_vec i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show natRep (E 0) (![1, 0] : Fin 2 → RatFunc ℚ) = (0 : Fin 2 → RatFunc ℚ)
    rw [natRep_gen]
    ext a; fin_cases a <;> simp [natGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  K_smul_vec i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show natRep (K (rootSl2 0)) (![1, 0] : Fin 2 → RatFunc ℚ) =
      natRep (algebraMap (RatFunc ℚ) Uq _) (![1, 0] : Fin 2 → RatFunc ℚ)
    rw [natRep_gen, AlgHom.commutes, Module.algebraMap_end_apply]
    ext a; fin_cases a <;>
      simp [natGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rootSl2, gramSl2, ratParam]

end RT.Witnesses.RepresentationTheory.QuantumGroup.ExtremalVector
