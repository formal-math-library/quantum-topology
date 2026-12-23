/-
Tests of the coaction of a representation of a group functor through a point.
-/
import Canon.Lemmas.Links2.GroupFunctor.Scalar
import Canon.Published2.GroupFunctor.Coaction

/-!
# Tests: the coaction through a point

* On the line of weight `n` of the multiplicative group a unit `w` coacts by `c ↦ w ^ n ⊗ c`.
* The unit of the group coacts by `v ↦ 1 ⊗ v`, and a product of points coacts one after the other.
* A map of algebras carries the coaction through a point to that through its image.
-/

namespace Published2.GroupFunctor.CoactionTest

universe u

open CategoryTheory TensorProduct

noncomputable section

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (V : Rep G)

theorem coaction_one (U : CommAlgCat.{u} k) (v : V) : V.coaction (1 : G.obj U) v = 1 ⊗ₜ v :=
  congrArg (fun f : Module.End U (U ⊗[k] V) => f (1 ⊗ₜ v)) (map_one (V.act U))

theorem coaction_mul {U : CommAlgCat.{u} k} (w w' : G.obj U) (v : V) :
    V.coaction (w * w') v = V.act U w (V.coaction w' v) :=
  congrArg (fun f : Module.End U (U ⊗[k] V) => f (1 ⊗ₜ v)) (map_mul (V.act U) w w')

theorem coaction_map {U U' : CommAlgCat.{u} k} (φ : U ⟶ U') (w : G.obj U) (v : V) :
    V.coaction ((G.map φ).hom w) v = φ.hom.toLinearMap.rTensor V (V.coaction w v) :=
  V.act_map φ w v

/-- On the line of weight `n` a unit `w` coacts by `c ↦ w ^ n ⊗ c`. -/
theorem coaction_weight (k : Type u) [CommRing k] (n : ℤ) (U : CommAlgCat.{u} k) (w : Uˣ) (c : k) :
    Rep.coaction (G := unitsFunctor k) ⟨k, weight k n⟩ w c = ((w ^ n : Uˣ) : U) ⊗ₜ[k] c :=
  weightHom_one_tmul k n w c

end

end Published2.GroupFunctor.CoactionTest
