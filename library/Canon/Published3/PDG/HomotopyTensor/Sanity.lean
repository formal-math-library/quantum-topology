import Canon.Published3.PDG.HomotopyTensor

/-!
# Tests for the tensor product on homotopy categories of p-DG modules

The functor takes the classes of `M` and `V` to that of `M ⊗ V`, and the classes of morphisms `f`
and `g` to those of `f ⊗ id` and `id ⊗ g`.
-/

namespace Published3.PDG.HomotopyTensorSanity

open CategoryTheory

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- Value. The functor takes `M` and `V` to `M ⊗ V`. -/
theorem homotopyTensor_obj (M : PDG.Mod A) (V : PDG.Mod B) :
    ((homotopyTensor.obj ((PDG.toHomotopy A).obj M)).obj ((PDG.toHomotopy B).obj V)).as =
      tensor M V :=
  rfl

/-- Value. For a fixed `M` the functor takes the class of `g` to that of `id ⊗ g`. -/
theorem homotopyTensor_obj_map (M : PDG.Mod A) {V W : PDG.Mod B} (g : V ⟶ W) :
    (homotopyTensor.obj ((PDG.toHomotopy A).obj M)).map ((PDG.toHomotopy B).map g) =
      (PDG.toHomotopy A).map ((tensorFunctor.obj M).map g) :=
  rfl

/-- Value. For a fixed `V` the functor takes the class of `f` to that of `f ⊗ id`. -/
theorem homotopyTensor_map_app {M N : PDG.Mod A} (f : M ⟶ N) (V : PDG.Mod B) :
    (homotopyTensor.map ((PDG.toHomotopy A).map f)).app ((PDG.toHomotopy B).obj V) =
      (PDG.toHomotopy A).map ((tensorFunctor.map f).app V) :=
  rfl

end Published3.PDG.HomotopyTensorSanity
