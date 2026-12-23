/-
The tensor product of a p-DG module and a p-complex as a functor of both.
-/
import Canon.Lemmas.PDG.Derived.ModCategory
import Canon.Published3.PDG.Tensor

/-!
# The tensor product of a p-DG module and a p-complex as a functor

Morphisms `f` of p-DG modules and `g` of p-complexes have a tensor product `f ⊗ g`, so that the
tensor product is a functor of both factors.

## Main definitions

* `Published3.PDG.tensorHom f g`: the morphism `f ⊗ g`.
* `Published3.PDG.tensorFunctor`: the functor `(M, V) ↦ M ⊗ V`.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- The tensor product `f ⊗ g` of a morphism of p-DG modules over `A` and a morphism of
p-complexes. -/
def tensorHom {M N : PDG.Mod A} {V W : PDG.Mod B} (f : M ⟶ N) (g : V ⟶ W) :
    tensor M V ⟶ tensor N W :=
  let φ : M.carrier ⊗[k] V.carrier →ₗ[A.carrier] N.carrier ⊗[k] W.carrier :=
    AlgebraTensorModule.map f.toLinearMap (PDG.Mod.Hom.base g)
  { toLinearMap := φ
    map_mem := fun _ _ hx => Submodule.map_mem_tensorGrading (f := PDG.Mod.Hom.base f)
      (g := PDG.Mod.Hom.base g) f.map_mem g.map_mem hx
    map_d := LinearMap.congr_fun <|
      show φ.restrictScalars k ∘ₗ
            (TensorProduct.map M.d LinearMap.id + TensorProduct.map LinearMap.id V.d) =
          (TensorProduct.map N.d LinearMap.id + TensorProduct.map LinearMap.id W.d) ∘ₗ
            φ.restrictScalars k from
        TensorProduct.ext' fun m v => by simp [φ, f.map_d, g.map_d] }

/-- The tensor product of identities is the identity. -/
theorem tensorHom_id (M : PDG.Mod A) (V : PDG.Mod B) : tensorHom (𝟙 M) (𝟙 V) = 𝟙 (tensor M V) :=
  PDG.Mod.Hom.ext <|
    AlgebraTensorModule.map_id (R := k) (A := A.carrier) (M := M.carrier) (N := V.carrier)

/-- The tensor product of composites is the composite of the tensor products. -/
theorem tensorHom_comp {M N P : PDG.Mod A} {U V W : PDG.Mod B} (f : M ⟶ N) (f' : N ⟶ P) (g : U ⟶ V)
    (g' : V ⟶ W) : tensorHom (f ≫ f') (g ≫ g') = tensorHom f g ≫ tensorHom f' g' :=
  PDG.Mod.Hom.ext <| AlgebraTensorModule.map_comp (R := k) (A := A.carrier) f'.toLinearMap
    f.toLinearMap (PDG.Mod.Hom.base g') (PDG.Mod.Hom.base g)

/-- The **tensor product** of a p-DG module over `A` and a p-complex as a functor of both factors:
it takes `M` and `V` to `M ⊗ V`, and morphisms `f` and `g` to `f ⊗ g`.

Convention: on the p-DG modules over any p-DG algebra `B` in place of p-complexes, as for `Published3.PDG.tensor`.

See more: khovanov-qi-approach-categorification-some p.15 -/
def tensorFunctor : PDG.Mod A ⥤ PDG.Mod B ⥤ PDG.Mod A where
  obj M :=
    { obj V := tensor M V
      map g := tensorHom (𝟙 M) g
      map_id V := tensorHom_id M V
      map_comp f g := by rw [← tensorHom_comp, Category.comp_id] }
  map f :=
    { app V := tensorHom f (𝟙 V)
      naturality V W g := by
        show tensorHom (𝟙 _) g ≫ tensorHom f (𝟙 W) = tensorHom f (𝟙 V) ≫ tensorHom (𝟙 _) g
        rw [← tensorHom_comp, ← tensorHom_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id M := NatTrans.ext (funext fun V => tensorHom_id M V)
  map_comp f g := NatTrans.ext (funext fun V =>
    (congrArg (tensorHom (f ≫ g)) (Category.comp_id (𝟙 V)).symm).trans
      (tensorHom_comp f g (𝟙 V) (𝟙 V)))

end Published3.PDG
