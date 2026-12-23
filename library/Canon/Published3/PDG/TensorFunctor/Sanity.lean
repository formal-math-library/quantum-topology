import Canon.Published3.PDG.TensorFunctor

/-!
# Tests for the tensor product of p-DG modules as a functor

On objects the functor is the tensor product.  Two morphisms `f` and `g` go to `f ⊗ g`, in whichever
order they are taken.
-/

namespace Published3.PDG.TensorFunctorSanity

open CategoryTheory TensorProduct

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- Value. The functor takes `M` and `V` to `M ⊗ V`. -/
theorem tensorFunctor_obj (M : PDG.Mod A) (V : PDG.Mod B) :
    (tensorFunctor.obj M).obj V = tensor M V :=
  rfl

/-- Value. For a fixed `M` the functor takes `g` to `id ⊗ g`. -/
theorem tensorFunctor_map_tmul (M : PDG.Mod A) {V W : PDG.Mod B} (g : V ⟶ W) (m : M.carrier)
    (v : V.carrier) :
    ((tensorFunctor.obj M).map g).toLinearMap (m ⊗ₜ[k] v) = m ⊗ₜ[k] g.toLinearMap v :=
  rfl

/-- Value. For a fixed `V` the functor takes `f` to `f ⊗ id`. -/
theorem tensorFunctor_map_app_tmul {M N : PDG.Mod A} (f : M ⟶ N) (V : PDG.Mod B) (m : M.carrier)
    (v : V.carrier) :
    ((tensorFunctor.map f).app V).toLinearMap (m ⊗ₜ[k] v) = f.toLinearMap m ⊗ₜ[k] v :=
  rfl

/-- Value. Together `f` and `g` give `f ⊗ g`. -/
theorem tensorFunctor_map_map {M N : PDG.Mod A} (f : M ⟶ N) {V W : PDG.Mod B} (g : V ⟶ W) :
    (tensorFunctor.map f).app V ≫ (tensorFunctor.obj N).map g = tensorHom f g := by
  refine (tensorHom_comp f (𝟙 N) (𝟙 V) g).symm.trans ?_
  rw [Category.comp_id, Category.id_comp]

end Published3.PDG.TensorFunctorSanity
