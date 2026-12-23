/-
Tests for the category of weight modules of the restricted unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledWeightCat
import Canon.QuantumGroup.UnrolledWeight.Sanity
import Canon.QuantumGroup.UnrolledTensor.Sanity
import Canon.Lemmas.QuantumGroup.UnrolledSignRep

/-!
# Tests for `QuantumGroup.UnrolledSl2.WeightModuleCat`

The tests read the category through its forgetful functor `WeightModuleCat.forget` to the
finite-dimensional representations of the unrolled quantum group.

* Link: the type of objects and the structures of the tuple `WeightModuleCat r`, which the
  type `WeightModuleCat.Obj r` carries as instances, are those of `WeightModuleB` with its right
  duals.
* Objects: they are exactly the weight modules; `H` is diagonalisable, `K` acts as `q ^ H`,
  `E ^ r` and `F ^ r` act as zero; the modules `V_α` and the one-dimensional modules are
  objects; the sign module (`K = -1` on a vector of weight `0`), a module on which `H` is not
  diagonalisable and, at `r = 2`, modules with `E ^ 2 ≠ 0` or `F ^ 2 ≠ 0` are not.
* Morphisms: exactly the linear maps commuting with the action, composed, added and multiplied
  by scalars as linear maps; the tensor product of morphisms is bilinear.
* Tensor product: on `V ⊗ W` the generators act as `H ⊗ 1 + 1 ⊗ H`, `K ⊗ K`, `1 ⊗ E + E ⊗ K`
  and `K⁻¹ ⊗ F + F ⊗ 1`; the unit object is `ℂ` with the action through the counit.
* Duals: on `V*` an element acts by the transpose of the action of its antipode, so the
  generators act as the transposes of `-H`, `K⁻¹`, `-E K⁻¹`, `-K F`; `d_V (f ⊗ w) = f w` and
  `b_V 1 = ∑ vᵢ ⊗ vᵢ*` for every basis; the contraction on the other side is not a morphism.
* The level `r = 1`, outside the range `r ≥ 2` of the source.
-/

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleCat

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {r : ℕ} [NeZero r]

/-! ### The category is `WeightModuleB` with its duals -/

/-- An object of `WeightModuleB r`, read as an object of the category `WeightModuleCat r`. -/
abbrev ofWeightModuleB (X : WeightModuleB r) : WeightModuleCat.Obj r :=
  X

/-- The type of objects is that of the category `WeightModuleB r`. -/
theorem eq_weightModuleB : WeightModuleCat.Obj r = WeightModuleB r :=
  rfl

/-- The structures of the category are those of `WeightModuleB r`: its category structure, the
sums and scalar multiples of its morphisms, its tensor structure and its right duals. -/
theorem instances_eq_weightModuleB :
    (instCategory : Category (WeightModuleCat.Obj r)) =
        (inferInstance : Category (WeightModuleB r)) ∧
      (instPreadditive : Preadditive (WeightModuleCat.Obj r)) =
        (inferInstance : Preadditive (WeightModuleB r)) ∧
      (instLinear : Linear ℂ (WeightModuleCat.Obj r)) =
        (inferInstance : Linear ℂ (WeightModuleB r)) ∧
      (instMonoidalCategory : MonoidalCategory (WeightModuleCat.Obj r)) =
        (inferInstance : MonoidalCategory (WeightModuleB r)) ∧
      (instRightRigidCategory : RightRigidCategory (WeightModuleCat.Obj r)) =
        (WeightModuleB.instRightRigidCategory : RightRigidCategory (WeightModuleB r)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Objects -/

/-- Every object is a weight module. -/
theorem isWeightModule_forget_obj (X : WeightModuleCat.Obj r) :
    isWeightModule r ((forget r).obj X) :=
  X.property

/-- The objects are exactly the finite-dimensional representations that are weight modules. -/
theorem exists_forget_obj_eq_iff (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) :
    (∃ X : WeightModuleCat.Obj r, (forget r).obj X = M) ↔ isWeightModule r M :=
  exists_obj_eq_iff r M

/-- An object is the sum of the eigenspaces of `H`. -/
theorem iSup_eigenspace_forget_obj (X : WeightModuleCat.Obj r) :
    ⨆ μ : ℂ, Module.End.eigenspace (((forget r).obj X).ρ H) μ = ⊤ :=
  X.property.1

/-- On an object `K` acts as `q ^ H`: by `exp (π i μ / r)` on a vector of `H`-eigenvalue `μ`. -/
theorem forget_obj_rho_K_apply (X : WeightModuleCat.Obj r) (μ : ℂ) (v : ((forget r).obj X).V)
    (hv : ((forget r).obj X).ρ H v = μ • v) :
    ((forget r).obj X).ρ K v = Complex.exp (Real.pi * Complex.I * μ / r) • v :=
  K_apply_of_H_apply r _ X.property μ v hv

/-- On an object `K` fixes the vectors of weight `2 r`, since `q ^ (2 r) = 1`: the parameter is
`q = exp (π i / r)`, a root of unity of order `2 r`. -/
theorem forget_obj_rho_K_apply_of_two_mul (X : WeightModuleCat.Obj r) (v : ((forget r).obj X).V)
    (hv : ((forget r).obj X).ρ H v = (2 * (r : ℂ)) • v) : ((forget r).obj X).ρ K v = v :=
  K_apply_of_obj_of_H_apply_two_mul r (NeZero.ne r) X v hv

/-- On an object `E ^ r` and `F ^ r` act as zero: the objects are modules over the restricted
algebra. -/
theorem forget_obj_rho_E_pow_and_F_pow (X : WeightModuleCat.Obj r) :
    ((forget r).obj X).ρ E ^ r = 0 ∧ ((forget r).obj X).ρ F ^ r = 0 :=
  ⟨X.property.2.2.1, X.property.2.2.2⟩

/-- For every complex `α` the category has an object of dimension `r` with a highest weight
vector of weight `α + r - 1`: the module `V_α`. -/
theorem exists_forget_obj_highestWeight (α : ℂ) :
    ∃ X : WeightModuleCat.Obj r, Module.finrank ℂ ((forget r).obj X).V = r ∧
      ∃ v : ((forget r).obj X).V, v ≠ 0 ∧ ((forget r).obj X).ρ E v = 0 ∧
        ((forget r).obj X).ρ H v = (α + r - 1) • v :=
  exists_obj_highestWeight r (NeZero.ne r) α

/-- The one-dimensional module on which `E` and `F` act by zero and `H` by `k r`, for an
integer `k`, is an object. -/
theorem exists_forget_obj_oneDim (k : ℤ) :
    ∃ X : WeightModuleCat.Obj r, Module.finrank ℂ ((forget r).obj X).V = 1 ∧
      ∀ v : ((forget r).obj X).V, ((forget r).obj X).ρ E v = 0 ∧
        ((forget r).obj X).ρ F v = 0 ∧ ((forget r).obj X).ρ H v = ((k : ℂ) * r) • v :=
  ⟨oneDimModule r k, Module.finrank_fin_fun ℂ,
    oneDimModule_rho_apply r k⟩

/-- The sign module, of dimension one with `E`, `F`, `H` acting by zero and `K` by `-1`, is not
an object: `K` does not act as `q ^ H` on it. -/
theorem not_exists_forget_obj_eq_signRep :
    ¬∃ X : WeightModuleCat.Obj r, (forget r).obj X = signRep r :=
  fun ⟨X, h⟩ => not_isWeightModule_signRep r (h ▸ X.property)

/-- A module on which `H` is not diagonalisable is not an object: there is one of dimension two
on which `E` and `F` act by zero, `K` by the identity and `H` by a nonzero operator of square
zero. -/
theorem exists_rep_not_forget_obj_H :
    ∃ M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)), M.ρ E = 0 ∧ M.ρ F = 0 ∧ M.ρ K = 1 ∧
      M.ρ H ≠ 0 ∧ M.ρ H ^ 2 = 0 ∧ ¬∃ X : WeightModuleCat.Obj r, (forget r).obj X = M := by
  obtain ⟨M, hE, hF, hK, hH, hH2, hM⟩ := exists_not_isWeightModule_H r
  exact ⟨M, hE, hF, hK, hH, hH2, fun h => hM ((exists_forget_obj_eq_iff M).1 h)⟩

/-- The vanishing of `E ^ r` is a condition of its own: at `r = 2` there is a module on which
`H` is diagonalisable, `K` acts as `q ^ H` and `F` by zero that is not an object, because
`E ^ 2 ≠ 0` on it. -/
theorem exists_rep_not_forget_obj_E :
    ∃ M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ 2)),
      (⨆ μ : ℂ, Module.End.eigenspace (M.ρ H) μ = ⊤) ∧
        (∀ (μ : ℂ) (v : M.V), M.ρ H v = μ • v → M.ρ K v = CGP.qPow 2 μ • v) ∧
        M.ρ F = 0 ∧ M.ρ E ^ 2 ≠ 0 ∧ ¬∃ X : WeightModuleCat.Obj 2, (forget 2).obj X = M := by
  obtain ⟨M, h1, h2, hF, hE, hM⟩ := exists_not_isWeightModule_E
  exact ⟨M, h1, h2, hF, hE, fun h => hM ((exists_forget_obj_eq_iff M).1 h)⟩

/-! ### Morphisms -/

/-- A morphism commutes with the action of every element of the algebra. -/
theorem forget_map_comp_action (X Y : WeightModuleCat.Obj r) (f : X ⟶ Y)
    (a : UnrolledSl2 ℂ (rootQ r)) :
    ((forget r).map f).1 ∘ₗ ((forget r).obj X).ρ a =
      ((forget r).obj Y).ρ a ∘ₗ ((forget r).map f).1 :=
  f.hom.2 a

/-- The morphisms are exactly the linear maps commuting with the action: each of them is the
map under exactly one morphism. -/
theorem existsUnique_forget_map_eq (X Y : WeightModuleCat.Obj r)
    (g : ((forget r).obj X).V →ₗ[ℂ] ((forget r).obj Y).V)
    (hg : ∀ a : UnrolledSl2 ℂ (rootQ r),
      g ∘ₗ ((forget r).obj X).ρ a = ((forget r).obj Y).ρ a ∘ₗ g) :
    ∃! f : X ⟶ Y, ((forget r).map f).1 = g :=
  existsUnique_hom r X Y g hg

/-- Composition and identities are those of linear maps, and morphisms are added and multiplied
by complex numbers as linear maps. -/
theorem forget_map_comp_id_smul_add (X Y Z : WeightModuleCat.Obj r) (c : ℂ) (f f' : X ⟶ Y)
    (g : Y ⟶ Z) :
    ((forget r).map (f ≫ g)).1 = ((forget r).map g).1 ∘ₗ ((forget r).map f).1 ∧
      ((forget r).map (𝟙 X)).1 = LinearMap.id ∧
      ((forget r).map (c • f + f')).1 = c • ((forget r).map f).1 + ((forget r).map f').1 :=
  ⟨rfl, rfl, rfl⟩

/-- Morphisms preserve weights. -/
theorem forget_map_H_apply (X Y : WeightModuleCat.Obj r) (f : X ⟶ Y) (μ : ℂ)
    (v : ((forget r).obj X).V) (hv : ((forget r).obj X).ρ H v = μ • v) :
    ((forget r).obj Y).ρ H (((forget r).map f).1 v) = μ • ((forget r).map f).1 v :=
  H_apply_hom r X Y f μ v hv

/-! ### The tensor product -/

/-- The representation under a tensor product is the tensor product of the representations, on
which the algebra acts through the coproduct, and the representation under the unit object is
the trivial representation `ℂ`. -/
theorem forget_obj_tensorObj_and_tensorUnit (X Y : WeightModuleCat.Obj r) :
    (forget r).obj (X ⊗ Y) = Hopf.FDRep.tensor ((forget r).obj X) ((forget r).obj Y) ∧
      (forget r).obj (𝟙_ (WeightModuleCat.Obj r)) =
        Hopf.FDRep.trivial ℂ (UnrolledSl2 ℂ (rootQ r)) :=
  ⟨rfl, rfl⟩

/-- On a tensor product the generators act as `H ⊗ 1 + 1 ⊗ H`, `K ⊗ K`, `1 ⊗ E + E ⊗ K` and
`K⁻¹ ⊗ F + F ⊗ 1`: through the coproduct of the source, not the opposite one. -/
theorem forget_obj_tensorObj_rho_apply_tmul (X Y : WeightModuleCat.Obj r)
    (v : ((forget r).obj X).V) (w : ((forget r).obj Y).V) :
    ((forget r).obj (X ⊗ Y)).ρ H (v ⊗ₜ[ℂ] w) =
        ((forget r).obj X).ρ H v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] ((forget r).obj Y).ρ H w ∧
      ((forget r).obj (X ⊗ Y)).ρ K (v ⊗ₜ[ℂ] w) =
        ((forget r).obj X).ρ K v ⊗ₜ[ℂ] ((forget r).obj Y).ρ K w ∧
      ((forget r).obj (X ⊗ Y)).ρ E (v ⊗ₜ[ℂ] w) =
        v ⊗ₜ[ℂ] ((forget r).obj Y).ρ E w +
          ((forget r).obj X).ρ E v ⊗ₜ[ℂ] ((forget r).obj Y).ρ K w ∧
      ((forget r).obj (X ⊗ Y)).ρ F (v ⊗ₜ[ℂ] w) =
        ((forget r).obj X).ρ Kinv v ⊗ₜ[ℂ] ((forget r).obj Y).ρ F w +
          ((forget r).obj X).ρ F v ⊗ₜ[ℂ] w :=
  ⟨WeightModuleB.tensorObj_rho_H_apply_tmul X Y v w,
    WeightModuleB.tensorObj_rho_K_apply_tmul X Y v w,
    WeightModuleB.tensorObj_rho_E_apply_tmul X Y v w,
    WeightModuleB.tensorObj_rho_F_apply_tmul X Y v w⟩

/-- On the unit object, the module `ℂ`, the algebra acts through the counit. -/
theorem forget_obj_tensorUnit_rho_apply (x : UnrolledSl2 ℂ (rootQ r)) (c : ℂ) :
    ((forget r).obj (𝟙_ (WeightModuleCat.Obj r))).ρ x c = Coalgebra.counit (R := ℂ) x * c :=
  rfl

/-- Tensoring with an object, on either side, is linear over `ℂ` on morphisms. -/
theorem whisker_smul_add (X Y Z : WeightModuleCat.Obj r) (c : ℂ) (f f' : X ⟶ Y) :
    (c • f + f') ▷ Z = c • (f ▷ Z) + f' ▷ Z ∧ Z ◁ (c • f + f') = c • (Z ◁ f) + Z ◁ f' := by
  have h1 : MonoidalPreadditive (WeightModuleCat.Obj r) :=
    inferInstanceAs (MonoidalPreadditive (WeightModuleB r))
  have h2 : MonoidalLinear ℂ (WeightModuleCat.Obj r) :=
    inferInstanceAs (MonoidalLinear ℂ (WeightModuleB r))
  exact ⟨by rw [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight],
    by rw [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul]⟩

/-! ### Duals -/

/-- The representation under the dual of `V` is the dual representation: the dual space, on
which an element `x` acts by the transpose of the action of its antipode. -/
theorem forget_obj_rightDual (X : WeightModuleCat.Obj r) (x : UnrolledSl2 ℂ (rootQ r))
    (φ : Module.Dual ℂ ((forget r).obj X).V) (v : ((forget r).obj X).V) :
    (forget r).obj Xᘁ = Hopf.FDRep.dual ((forget r).obj X) ∧
      (show Module.Dual ℂ ((forget r).obj X).V from ((forget r).obj Xᘁ).ρ x φ) v =
        φ (((forget r).obj X).ρ (HopfAlgebra.antipode ℂ x) v) :=
  ⟨rfl, rfl⟩

/-- On the dual of `V` the generators `H`, `K`, `E`, `F` act by the transposes of `-H`, `K⁻¹`,
`-E K⁻¹` and `-K F`. -/
theorem forget_obj_rightDual_rho (X : WeightModuleCat.Obj r)
    (φ : Module.Dual ℂ ((forget r).obj X).V) :
    ((forget r).obj Xᘁ).ρ H φ = -(φ ∘ₗ ((forget r).obj X).ρ H) ∧
      ((forget r).obj Xᘁ).ρ K φ = φ ∘ₗ ((forget r).obj X).ρ Kinv ∧
      ((forget r).obj Xᘁ).ρ E φ =
        -(φ ∘ₗ (((forget r).obj X).ρ E * ((forget r).obj X).ρ Kinv)) ∧
      ((forget r).obj Xᘁ).ρ F φ =
        -(φ ∘ₗ (((forget r).obj X).ρ K * ((forget r).obj X).ρ F)) :=
  ⟨WeightModuleB.rightDual_rho_H X φ, WeightModuleB.rightDual_rho_K X φ,
    WeightModuleB.rightDual_rho_E X φ, WeightModuleB.rightDual_rho_F X φ⟩

/-- The duality morphism `d_V : V* ⊗ V → ℂ` is `f ⊗ w ↦ f w`. -/
theorem forget_map_evaluation_apply_tmul (X : WeightModuleCat.Obj r)
    (φ : Module.Dual ℂ ((forget r).obj X).V) (v : ((forget r).obj X).V) :
    ((forget r).map (ε_ X Xᘁ)).1 (φ ⊗ₜ[ℂ] v) = φ v :=
  rfl

/-- The duality morphism `b_V : ℂ → V ⊗ V*` is `1 ↦ ∑ vᵢ ⊗ vᵢ*`, for every basis `vᵢ` of `V`
with dual basis `vᵢ*`. -/
theorem forget_map_coevaluation_apply_one (X : WeightModuleCat.Obj r) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ ((forget r).obj X).V) :
    ((forget r).map (η_ X Xᘁ)).1 (1 : ℂ) = ∑ i, b i ⊗ₜ[ℂ] b.coord i :=
  WeightModuleB.coevaluation_hom_apply_one X b

/-- The contraction on the other side, `v ⊗ f ↦ f v`, is not the map under a morphism from
`V ⊗ V*` to the unit object, for the module `V = V_0` at `r = 2`: the duality morphisms of
`V*` sit on one side only. -/
theorem not_exists_forget_map_eq_contractLeft_comp_comm :
    ¬∃ f : ofWeightModuleB (typicalModule 2 0) ⊗ (ofWeightModuleB (typicalModule 2 0))ᘁ ⟶
        𝟙_ (WeightModuleCat.Obj 2),
      ((forget 2).map f).1 = contractLeft ℂ (Fin 2 → ℂ) ∘ₗ
        (TensorProduct.comm ℂ (Fin 2 → ℂ) (Module.Dual ℂ (Fin 2 → ℂ))).toLinearMap :=
  fun ⟨f, hf⟩ =>
    WeightModuleB.not_isRepHom_contractLeft_comp_comm (hf ▸ ((forget 2).map f).2)

/-- The dual of the one-dimensional module of weight `k r` has weight `-k r`. -/
theorem forget_obj_rightDual_oneDimModule_rho_H (k : ℤ) (φ : Module.Dual ℂ (Fin 1 → ℂ)) :
    ((forget r).obj (ofWeightModuleB (oneDimModule r k))ᘁ).ρ H φ = (-((k : ℂ) * r)) • φ :=
  WeightModuleB.rightDual_oneDimModule_rho_H k φ

/-- The dual of `V_(-α)` is isomorphic to `V_α`, for every complex `α`. -/
theorem nonempty_typicalModule_iso_rightDual (α : ℂ) :
    Nonempty (ofWeightModuleB (typicalModule r α) ≅
      (ofWeightModuleB (typicalModule r (-α)))ᘁ) :=
  (WeightModuleB.exists_typicalModule_iso_rightDual α).elim fun e _ => ⟨e⟩

/-! ### The level `r = 1`, outside the range of the source -/

/-- At `r = 1`, where `q = -1`, the generators `E` and `F` act by zero on every object and on
every tensor product of objects. -/
theorem forget_obj_rho_E_F_one (X Y : WeightModuleCat.Obj 1) :
    ((forget 1).obj X).ρ E = 0 ∧ ((forget 1).obj X).ρ F = 0 ∧
      ((forget 1).obj (X ⊗ Y)).ρ E = 0 ∧ ((forget 1).obj (X ⊗ Y)).ρ F = 0 :=
  ⟨(WeightModuleB.tensorObj_one X Y).1, (WeightModuleB.tensorObj_one X Y).2.1,
    (WeightModuleB.tensorObj_one X Y).2.2.1, (WeightModuleB.tensorObj_one X Y).2.2.2.1⟩

end WeightModuleCat

end UnrolledSl2

end QuantumGroup
