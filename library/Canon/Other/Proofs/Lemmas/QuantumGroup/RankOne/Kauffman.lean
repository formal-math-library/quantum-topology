import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalObject
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Braided
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The natural module of quantum `sl₂` and the Kauffman bracket

The natural tilting module has a cap and a cup that satisfy the zigzag identities, with loop value
`-(ζ + ζ⁻¹)`, and for `ζ = s²` its braiding by the R-matrix is `s + s⁻¹ e`, where `e` is the cap
followed by the cup.

## Main definitions and results

* `Canon.NaturalModule.naturalCap`, `Canon.NaturalModule.naturalCup`
* `Canon.NaturalModule.naturalCup_comp_naturalCap`
* `Canon.NaturalModule.braiding_naturalTiltingObject`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct Matrix Coalgebra

namespace Canon.NaturalModule

open LusztigSpecialisation

variable {k : Type} [Field k] [CharZero k] (ζ : kˣ)

attribute [local instance] naturalModule naturalScalarTower

/-- The invariant form of the natural module. -/
def naturalFormMatrixAt : Matrix (Fin 2) (Fin 2) k := !![0, -(ζ : k); 1, 0]

omit [CharZero k] in
/-- The square of the invariant form is the scalar `-ζ`. -/
lemma naturalFormMatrixAt_mul_self :
    naturalFormMatrixAt ζ * naturalFormMatrixAt ζ = (-(ζ : k)) • 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [naturalFormMatrixAt, Matrix.mul_apply]

/-- The coevaluation vector of the natural module. -/
def naturalCupVector : (Fin 2 → k) ⊗[k] (Fin 2 → k) :=
  (-(ζ : k)) • (vPos ⊗ₜ vNeg) + vNeg ⊗ₜ vPos

/-- The evaluation functional of the natural module. -/
def naturalCapMap : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] k :=
  (-((ζ⁻¹ : kˣ) : k)) • TensorProduct.lift (Matrix.toLinearMap₂' k (naturalFormMatrixAt ζ))

omit [CharZero k] in
/-- The evaluation on two vectors, in coordinates. -/
lemma naturalCapMap_tmul (x y : Fin 2 → k) :
    naturalCapMap ζ (x ⊗ₜ y) = x 0 * y 1 - ((ζ⁻¹ : kˣ) : k) * (x 1 * y 0) := by
  simp [naturalCapMap, naturalFormMatrixAt, Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct]
  field_simp
  ring

/-- The natural module as an object of the category of finite-dimensional modules. -/
abbrev naturalModuleObject : FinDimModule k (LusztigSpecialisation (CartanDatum.typeA 1) ζ) :=
  (naturalTiltingObject ζ).obj

/-- The action on the square of the natural module, through matrices. -/
def squareAction (h : LusztigSpecialisation (CartanDatum.typeA 1) ζ) :
    Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  ∑ i ∈ (ℛ k h).index, TensorProduct.map
    (Matrix.toLin' (naturalSpecialisation ζ ((ℛ k h).left i)))
    (Matrix.toLin' (naturalSpecialisation ζ ((ℛ k h).right i)))

/-- The action through matrices on a product of two vectors. -/
lemma squareAction_tmul (h : LusztigSpecialisation (CartanDatum.typeA 1) ζ) (x y : Fin 2 → k) :
    squareAction ζ h (x ⊗ₜ[k] y) =
      ∑ i ∈ (ℛ k h).index, (naturalSpecialisation ζ ((ℛ k h).left i) *ᵥ x) ⊗ₜ[k]
        (naturalSpecialisation ζ ((ℛ k h).right i) *ᵥ y) := by
  simp [squareAction]

/-- The square of the natural module acts through the matrices. -/
lemma action_square (h : LusztigSpecialisation (CartanDatum.typeA 1) ζ) :
    (MonoidalCategory.tensorObj (naturalModuleObject ζ) (naturalModuleObject ζ)).action h =
      squareAction ζ h :=
  TensorProduct.ext' fun (x y : Fin 2 → k) =>
    (FinDimModule.tensorAction_tmul (naturalModuleObject ζ) (naturalModuleObject ζ) h x y).trans
      (squareAction_tmul ζ h x y).symm

/-- Evaluation of the natural module against itself, as a morphism. -/
def naturalCapHom : naturalModuleObject ζ ⊗ naturalModuleObject ζ ⟶ 𝟙_ _ :=
  ⟨FGModuleCat.ofHom (naturalCapMap ζ), fun h => TensorProduct.ext' fun (x y : Fin 2 → k) => by
    refine Eq.trans (congrArg (naturalCapMap ζ)
      (LinearMap.congr_fun (action_square ζ h) (x ⊗ₜ y))) ?_
    show naturalCapMap ζ (squareAction ζ h (x ⊗ₜ y)) =
      Coalgebra.counit (R := k) h * naturalCapMap ζ (x ⊗ₜ y)
    rw [squareAction_tmul, map_sum]
    let J := naturalFormMatrixAt ζ
    let ρ := naturalSpecialisation ζ
    have key : ∀ a b, (ρ a *ᵥ x) ⬝ᵥ J *ᵥ (ρ b *ᵥ y) =
        x ⬝ᵥ J *ᵥ (ρ (HopfAlgebra.antipode k a * b) *ᵥ y) := fun a b => by
      rw [map_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        show J * ρ (HopfAlgebra.antipode k a) = (ρ a)ᵀ * J from
          (naturalSpecialisation_transpose_mul ζ a).symm, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec y (ρ a)ᵀ, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    simp only [naturalCapMap, LinearMap.smul_apply, TensorProduct.lift.tmul,
      Matrix.toLinearMap₂'_apply', smul_eq_mul, ← Finset.mul_sum]
    show _ * ∑ i ∈ (ℛ k h).index, (ρ ((ℛ k h).left i) *ᵥ x) ⬝ᵥ J *ᵥ (ρ ((ℛ k h).right i) *ᵥ y) = _
    simp only [key]
    have e := congrArg (fun a => x ⬝ᵥ J *ᵥ (ρ a *ᵥ y))
      (HopfAlgebra.sum_antipode_mul_eq_smul (ℛ k h))
    simp only [map_sum, map_smul, map_one, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at e
    rw [e, mul_left_comm]⟩

/-- Coevaluation of the natural module with itself, as a morphism. -/
def naturalCupHom :
    𝟙_ _ ⟶ MonoidalCategory.tensorObj (naturalModuleObject ζ) (naturalModuleObject ζ) :=
  ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton k _ (naturalCupVector ζ)),
    fun h => LinearMap.ext fun (c : k) => by
    refine Eq.trans ?_ (LinearMap.congr_fun (action_square ζ h) (c • naturalCupVector ζ)).symm
    show (Coalgebra.counit (R := k) h * c) • naturalCupVector ζ =
      squareAction ζ h (c • naturalCupVector ζ)
    rw [map_smul, mul_comm, mul_smul]
    congr 1
    rw [naturalCupVector, map_add, map_smul, squareAction_tmul, squareAction_tmul]
    let J := naturalFormMatrixAt ζ
    let ρ := naturalSpecialisation ζ
    have hJ : ∀ a, J * (ρ a)ᵀ = ρ (HopfAlgebra.antipode k a) * J := fun a => by
      have hz : (-(ζ : k)) ≠ 0 := neg_ne_zero.2 ζ.ne_zero
      refine smul_right_injective _ hz ?_
      dsimp only
      calc (-(ζ : k)) • (J * (ρ a)ᵀ) = J * ((ρ a)ᵀ * J) * J := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, naturalFormMatrixAt_mul_self,
              Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
        _ = J * J * ρ (HopfAlgebra.antipode k a) * J := by
            rw [show (ρ a)ᵀ * J = J * ρ (HopfAlgebra.antipode k a) from
              naturalSpecialisation_transpose_mul ζ a, ← Matrix.mul_assoc J J]
        _ = _ := by rw [naturalFormMatrixAt_mul_self, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.one_mul]
    have e : ∑ i ∈ (ℛ k h).index, ρ ((ℛ k h).left i) * (J * (ρ ((ℛ k h).right i))ᵀ) =
        Coalgebra.counit (R := k) h • J := by
      simp only [hJ, ← Matrix.mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum,
        HopfAlgebra.sum_mul_antipode_eq_smul, map_smul, map_one, Matrix.smul_mul, Matrix.one_mul]
    refine (((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).ext_elem
      fun ⟨a, b⟩ => ?_)
    show _ = ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).repr
      ((-(ζ : k)) • ∑ i ∈ (ℛ k h).index, (ρ ((ℛ k h).left i) *ᵥ vPos) ⊗ₜ
          (ρ ((ℛ k h).right i) *ᵥ vNeg) +
        ∑ i ∈ (ℛ k h).index, (ρ ((ℛ k h).left i) *ᵥ vNeg) ⊗ₜ (ρ ((ℛ k h).right i) *ᵥ vPos)) (a, b)
    have eab := congrFun (congrFun e a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at eab
    simp only [map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.coe_finsetSum, Finset.sum_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      Pi.basisFun_repr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (eab.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
    · fin_cases a <;> fin_cases b <;> simp [J, naturalFormMatrixAt, vPos, vNeg]
    · simp [J, naturalFormMatrixAt, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two,
        vPos, vNeg]
      ring⟩

variable [(tiltingModules (CartanDatum.typeA 1) ζ).IsMonoidal]

/-- The cap on the natural tilting module. -/
def naturalCap : naturalTiltingObject ζ ⊗ naturalTiltingObject ζ ⟶ 𝟙_ _ :=
  ObjectProperty.homMk (naturalCapHom ζ)

/-- The cup on the natural tilting module. -/
def naturalCup : 𝟙_ _ ⟶ naturalTiltingObject ζ ⊗ naturalTiltingObject ζ :=
  ObjectProperty.homMk (naturalCupHom ζ)

omit [(tiltingModules (CartanDatum.typeA 1) ζ).IsMonoidal] in
/-- A morphism of tilting modules is determined by its values. -/
lemma tilting_hom_ext {X Y : (tiltingModules (CartanDatum.typeA 1) ζ).FullSubcategory}
    {f g : X ⟶ Y} (h : ∀ x, f.hom.hom.hom.hom x = g.hom.hom.hom.hom x) : f = g :=
  ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext h)))

/-- The first zigzag identity. -/
theorem naturalZigzag :
    naturalTiltingObject ζ ◁ naturalCup ζ ≫ (α_ _ _ _).inv ≫
      naturalCap ζ ▷ naturalTiltingObject ζ =
      (ρ_ (naturalTiltingObject ζ)).hom ≫ (λ_ (naturalTiltingObject ζ)).inv := by
  rw [← cancel_mono (λ_ (naturalTiltingObject ζ)).hom, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← cancel_epi (ρ_ (naturalTiltingObject ζ)).inv,
    Iso.inv_hom_id]
  refine tilting_hom_ext ζ fun (x : Fin 2 → k) => ?_
  show TensorProduct.lid k (Fin 2 → k) (TensorProduct.map (naturalCapMap ζ) LinearMap.id
    ((TensorProduct.assoc k (Fin 2 → k) (Fin 2 → k) (Fin 2 → k)).symm
      (x ⊗ₜ ((1 : k) • naturalCupVector ζ)))) = x
  simp [naturalCupVector, TensorProduct.tmul_add, TensorProduct.tmul_smul, naturalCapMap_tmul]
  funext j; fin_cases j <;> simp

/-- The second zigzag identity. -/
theorem naturalZigzag' :
    naturalCup ζ ▷ naturalTiltingObject ζ ≫ (α_ _ _ _).hom ≫
      naturalTiltingObject ζ ◁ naturalCap ζ =
      (λ_ (naturalTiltingObject ζ)).hom ≫ (ρ_ (naturalTiltingObject ζ)).inv := by
  rw [← cancel_mono (ρ_ (naturalTiltingObject ζ)).hom, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← cancel_epi (λ_ (naturalTiltingObject ζ)).inv,
    Iso.inv_hom_id]
  refine tilting_hom_ext ζ fun (x : Fin 2 → k) => ?_
  show TensorProduct.rid k (Fin 2 → k) (TensorProduct.map LinearMap.id (naturalCapMap ζ)
    ((TensorProduct.assoc k (Fin 2 → k) (Fin 2 → k) (Fin 2 → k))
      (((1 : k) • naturalCupVector ζ) ⊗ₜ x))) = x
  simp [naturalCupVector, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', naturalCapMap_tmul]
  funext j; fin_cases j <;> simp

/-- A loop has the value `-(ζ + ζ⁻¹)`. -/
theorem naturalCup_comp_naturalCap :
    naturalCup ζ ≫ naturalCap ζ = (-((ζ : k) + ((ζ⁻¹ : kˣ) : k))) • 𝟙 _ := by
  refine tilting_hom_ext ζ fun (c : k) => ?_
  show naturalCapMap ζ (c • naturalCupVector ζ) = (-((ζ : k) + ((ζ⁻¹ : kˣ) : k))) * c
  simp [naturalCupVector, naturalCapMap_tmul]
  ring

omit [(tiltingModules (CartanDatum.typeA 1) ζ).IsMonoidal] in
/-- The R-matrix braiding on two basis vectors of the natural module. -/
lemma rMatrixSwap_natural {s : kˣ} (hs : s ^ 2 = ζ) (a b : Fin 2) :
    (rMatrixSwap (naturalTiltingObject ζ).property.1 (naturalTiltingObject ζ).property.1 s :
        (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k))
      ((Pi.single a 1 : Fin 2 → k) ⊗ₜ (Pi.single b 1 : Fin 2 → k)) =
      (s : k) • ((Pi.single a 1 : Fin 2 → k) ⊗ₜ (Pi.single b 1 : Fin 2 → k)) +
        ((s⁻¹ : kˣ) : k) • (naturalCapMap ζ ((Pi.single a 1 : Fin 2 → k) ⊗ₜ
          (Pi.single b 1 : Fin 2 → k)) • naturalCupVector ζ) := by
  have hp : (Pi.single 0 1 : Fin 2 → k) = vPos := by
    funext j; fin_cases j <;> simp [vPos]
  have hn : (Pi.single 1 1 : Fin 2 → k) = vNeg := by
    funext j; fin_cases j <;> simp [vNeg]
  have hmem : ∀ a : Fin 2, (Pi.single a 1 : Fin 2 → k) ∈
      weightSpace (CartanDatum.typeA 1) ζ (Fin 2 → k) ![1 - 2 * (a : ℤ)] := fun a => by
    fin_cases a
    · simpa [hp] using vPos_mem ζ
    · simpa [hn] using vNeg_mem ζ
  have hB : ∀ (v : Fin 2 → k) m, 2 ≤ m → eAct (naturalTiltingObject ζ).obj m v = 0 := fun v m hm =>
    (action_E ζ (x := lusztigForm.dividedE _ 0 m) rfl v).trans
      (by rw [if_neg (by omega), if_neg (by omega)]; rfl)
  let term : ℕ → (Fin 2 → k) ⊗[k] (Fin 2 → k) := fun m =>
    (rankOneRCoeff ζ m * unitZpow s ((1 - 2 * (a : ℤ) + 2 * m) * (1 - 2 * (b : ℤ) - 2 * m))) •
      ((if m = 0 then (Pi.single b 1 : Fin 2 → k)
          else if m = 1 then (Pi.single b 1 : Fin 2 → k) 0 • vNeg else 0) ⊗ₜ[k]
        (if m = 0 then (Pi.single a 1 : Fin 2 → k)
          else if m = 1 then (Pi.single a 1 : Fin 2 → k) 1 • vPos else 0))
  refine Eq.trans ((rMatrixSwap_tmul (naturalTiltingObject ζ).property.1
    (naturalTiltingObject ζ).property.1 (s := s) (hmem a) (hmem b) (hB _)).trans
    (Finset.sum_congr rfl (g := term) fun m _ => congrArg₂ HSMul.hSMul rfl
      (congrArg₂ (fun (x y : Fin 2 → k) => x ⊗ₜ[k] y)
        (action_F ζ (x := lusztigForm.dividedF _ 0 m) rfl (Pi.single b 1))
        (action_E ζ (x := lusztigForm.dividedE _ 0 m) rfl (Pi.single a 1))))) ?_
  subst hs
  show ∑ m ∈ Finset.range 2, term m =
    ((s : k) • ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)) +
      ((s⁻¹ : kˣ) : k) • (naturalCapMap (s ^ 2) ((Pi.single a 1 : Fin 2 → k) ⊗ₜ
        (Pi.single b 1 : Fin 2 → k)) • naturalCupVector (s ^ 2)) :
      (Fin 2 → k) ⊗[k] (Fin 2 → k))
  simp only [term, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  fin_cases a <;> fin_cases b <;>
    simp [hp, hn, rankOneRCoeff, qFactorial, qNat, qInt, unitZpow, naturalCapMap_tmul,
      naturalCupVector, smul_smul, smul_add]
  all_goals match_scalars
  all_goals field_simp
  all_goals ring

/-- The R-matrix braiding of the natural module is given by the Kauffman bracket. -/
theorem braiding_naturalTiltingObject {s : kˣ} (hs : s ^ 2 = ζ) :
    letI := rankOneBraided hs
    (BraidedCategory.braiding (naturalTiltingObject ζ) (naturalTiltingObject ζ)).hom =
      (s : k) • 𝟙 _ + ((s⁻¹ : kˣ) : k) • (naturalCap ζ ≫ naturalCup ζ) := by
  refine tilting_hom_ext ζ fun t => ?_
  exact LinearMap.congr_fun (((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).ext
    fun ⟨a, b⟩ => by
      rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
      exact rMatrixSwap_natural ζ hs a b) t

end Canon.NaturalModule

end
