/-
The action of the tube algebra on the morphisms into and out of a half-braided object.
-/
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.TubeCategory

/-!
# The action of the tube algebra on a half-braided object

Let `C` be a pivotal linear monoidal category. The tube algebra of an object `V` consists of the
string nets on the annulus with the point `V` on both boundary circles; the nets from `V` to any
object `W` form the space `TensorCat.Tube.Hom k V W`. Fill the hole of the annulus with a disc that
has one marked point, coloured by an object `X` of the Drinfeld centre of `C`. The nets then act
on the morphisms between `X` and the objects of `C`: a strand that runs around the hole is pulled
across `X` by its half-braiding.

* `Published.TubeAlgebra.actionOnHomTo`: the action on the spaces `Hom (V, X)`.
* `Published.TubeAlgebra.actionOnHomFrom`: the action on the spaces `Hom (X, V)`.
-/

universe w v u

noncomputable section

namespace Published.TubeAlgebra

open CategoryTheory MonoidalCategory DirectSum TensorCat

attribute [local instance] PivotalCategoryB.leftDualPairing

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The strand `S` of a cut net `f : S ⊗ V ⟶ W ⊗ S` closed to a loop through an object `X` of the
Drinfeld centre, for a morphism `s : W ⟶ X`: the left partial trace over `S` of the composite
`S ⊗ V ⟶ W ⊗ S ⟶ X ⊗ S ≅ S ⊗ X` of `f`, `s` and the half-braiding of `X`. The map is linear in
`f` and in `s`. -/
def loopTo (X : DrinfeldCenter C) (V W S : C) :
    (S ⊗ V ⟶ W ⊗ S) →ₗ[k] (W ⟶ (DrinfeldCenter.forget C).obj X) →ₗ[k]
      (V ⟶ (DrinfeldCenter.forget C).obj X) :=
  LinearMap.mk₂ k
    (fun f s => Pivotal.leftPartialTrace S (Sᘁ : C)
      (f ≫ s ▷ S ≫ (DrinfeldCenter.halfBraiding X S).hom))
    (by intro f f' g; simp [Pivotal.leftPartialTrace])
    (by intro c f g; simp [Pivotal.leftPartialTrace])
    (by intro f g g'; simp [Pivotal.leftPartialTrace])
    (by intro c f g; simp [Pivotal.leftPartialTrace])

/-- The strand `S` of a cut net `f : S ⊗ V ⟶ W ⊗ S` closed to a loop through an object `X` of the
Drinfeld centre, for a morphism `s : X ⟶ V`: the right partial trace over `S` of the composite
`X ⊗ S ≅ S ⊗ X ⟶ S ⊗ V ⟶ W ⊗ S` of the half-braiding of `X`, `s` and `f`. The map is linear in
`f` and in `s`. -/
def loopFrom (X : DrinfeldCenter C) (V W S : C) :
    (S ⊗ V ⟶ W ⊗ S) →ₗ[k] ((DrinfeldCenter.forget C).obj X ⟶ V) →ₗ[k]
      ((DrinfeldCenter.forget C).obj X ⟶ W) :=
  LinearMap.mk₂ k
    (fun f s => Pivotal.rightPartialTrace S (Sᘁ : C)
      ((DrinfeldCenter.halfBraiding X S).hom ≫ S ◁ s ≫ f))
    (by intro f f' g; simp [Pivotal.rightPartialTrace])
    (by intro c f g; simp [Pivotal.rightPartialTrace])
    (by intro f g g'; simp [Pivotal.rightPartialTrace])
    (by intro c f g; simp [Pivotal.rightPartialTrace])

open scoped Classical in
/-- The action of the tube algebra on the morphisms into an object `X` of the Drinfeld centre. A
string net on the annulus from `V` to `W` turns a morphism `s : W ⟶ X` of `C` into a morphism
`V ⟶ X`. For the net with the strand `S` across the radius and `f : S ⊗ V ⟶ W ⊗ S` in the
rectangle, this is the left partial trace over `S` of the composite
`S ⊗ V ⟶ W ⊗ S ⟶ X ⊗ S ≅ S ⊗ X` of `f`, `s` and the half-braiding of `X`: the strand closes to a
loop that crosses `X`. For `W = V` the tube algebra of `V` acts on `Hom (V, X)`.

See more: muger-subfactors-categories-ii p.31
See more: standard notion (the action of the tube algebra given by a half-braiding: Popa, Shlyakhtenko, Vaes,
Cohomology and L²-Betti numbers for subfactors and quasi-regular inclusions, arXiv:1511.07329,
Proposition 3.14, (3.12) (after Izumi, 2000); Popa, Shlyakhtenko, Vaes, Cohomology and L2-Betti
numbers for subfactors)
Convention: nets on the annulus are cut along a radius, as in the tube category; a loop carries no weight, and Müger's normalisation of the tube algebra differs from this one by scalars; a composite of nets acts by its second net first. -/
def actionOnHomTo (X : DrinfeldCenter C) (V W : C) :
    Tube.Hom k V W →ₗ[k] (W ⟶ (DrinfeldCenter.forget C).obj X) →ₗ[k]
      (V ⟶ (DrinfeldCenter.forget C).obj X) :=
  (Tube.slide k V W).liftQ (toModule k C _ fun S => loopTo k X V W S) (by
    rw [Tube.slide, Submodule.span_le]
    rintro _ ⟨A, B, φ, f, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toModule_lof, toModule_lof, sub_eq_zero]
    refine LinearMap.ext fun s => ?_
    have h := Pivotal.leftPartialTrace_cyclic A (Aᘁ : C) B (Bᘁ : C) φ
      (PivotalCategoryB.matesAgree φ) (f ≫ s ▷ A ≫ (DrinfeldCenter.halfBraiding X A).hom)
    simp only [loopTo, LinearMap.mk₂_apply, Category.assoc] at h ⊢
    rw [h, ← DrinfeldCenter.halfBraiding_naturality, whisker_exchange_assoc])

open scoped Classical in
/-- The action of the tube algebra on the morphisms out of an object `X` of the Drinfeld centre. A
string net on the annulus from `V` to `W` turns a morphism `s : X ⟶ V` of `C` into a morphism
`X ⟶ W`. For the net with the strand `S` across the radius and `f : S ⊗ V ⟶ W ⊗ S` in the
rectangle, this is the right partial trace over `S` of the composite
`X ⊗ S ≅ S ⊗ X ⟶ S ⊗ V ⟶ W ⊗ S` of the half-braiding of `X`, `s` and `f`: the strand closes to a
loop that crosses `X`. For `W = V` the tube algebra of `V` acts on `Hom (X, V)`.

See more: muger-subfactors-categories-ii p.31
See more: standard notion (the action of the tube algebra given by a half-braiding: Popa, Shlyakhtenko, Vaes,
Cohomology and L²-Betti numbers for subfactors and quasi-regular inclusions, arXiv:1511.07329,
Proposition 3.14, (3.12) (after Izumi, 2000); Popa, Shlyakhtenko, Vaes, Cohomology and L2-Betti
numbers for subfactors)
Convention: nets on the annulus are cut along a radius, as in the tube category; a loop carries no weight, and Müger's normalisation of the tube algebra differs from this one by scalars; a composite of nets acts by its first net first. -/
def actionOnHomFrom (X : DrinfeldCenter C) (V W : C) :
    Tube.Hom k V W →ₗ[k] ((DrinfeldCenter.forget C).obj X ⟶ V) →ₗ[k]
      ((DrinfeldCenter.forget C).obj X ⟶ W) :=
  (Tube.slide k V W).liftQ (toModule k C _ fun S => loopFrom k X V W S) (by
    rw [Tube.slide, Submodule.span_le]
    rintro _ ⟨A, B, φ, f, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toModule_lof, toModule_lof, sub_eq_zero]
    refine LinearMap.ext fun s => ?_
    have h := Pivotal.rightPartialTrace_cyclic A (Aᘁ : C) B (Bᘁ : C) φ
      (PivotalCategoryB.matesAgree φ) ((DrinfeldCenter.halfBraiding X B).hom ≫ B ◁ s ≫ f)
    simp only [loopFrom, LinearMap.mk₂_apply, Category.assoc] at h ⊢
    rw [← h, DrinfeldCenter.halfBraiding_naturality_assoc, whisker_exchange_assoc])

end Published.TubeAlgebra
