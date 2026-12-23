/-
Tests of the representations of comodules and the comodules of representations.
-/
import Canon.Lemmas.Links2.GroupFunctor.LineComodule
import Canon.Published2.GroupFunctor.Comodule

/-!
# Tests: comodules and representations

* A point `g` acts on the line of a group-like element `a` as the scalar `g a`.
* On the regular comodule the points act by right translation of functions.
* The comodule of the representation of a comodule `M` is `M`, and the representation of the
  comodule of a representation `V` is `V`.
-/

namespace Published2.GroupFunctor.ComoduleTest

universe u

open CategoryTheory TensorProduct

noncomputable section

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A point `g` acts on the line of a group-like element `a` as the scalar `g a`. -/
theorem ofComod_line_act (a : H) (ha : IsGroupLikeElem k a) (R : CommAlgCat.{u} k)
    (g : AffineGroup.Points k H R) (c : k) :
    ((Rep.ofComod k H).obj (groupLikeLine a ha)).act R g (1 ⊗ₜ c) = g.hom a ⊗ₜ[k] c :=
  (comodHom_apply (groupLikeLine a ha) g c).trans rfl

/-- The regular comodule: `H` with its comultiplication. -/
def regular (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    Comod.{u, u, u} k H where
  carrier := H
  coact := Coalgebra.comul
  coassoc := LinearMap.ext (Coalgebra.coassoc_apply)
  counit := LinearMap.ext Coalgebra.lTensor_counit_comul

/-- The value of a function on `Spec H` at a point `x`, after a base change. -/
def valueAt {R : Type u} [CommRing R] [Algebra k R] (x : AffineGroup.Points k H R) :
    R ⊗[k] H →ₗ[R] R :=
  LinearMap.liftBaseChange R x.hom.toLinearMap

/-- A point `g` acts on functions by right translation: `(g f) x = f (x g)`. -/
theorem valueAt_regular {R : CommAlgCat.{u} k} (x g : AffineGroup.Points k H R) (f : H) :
    valueAt x (((Rep.ofComod k H).obj (regular k H)).act R g (1 ⊗ₜ f)) = (x * g).hom f := by
  have h : ∀ t : H ⊗[k] H, valueAt x (TensorProduct.comm k H R (g.hom.toLinearMap.lTensor H t)) =
      Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map x.hom g.hom t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a b => exact (LinearMap.liftBaseChange_tmul ..).trans (mul_comm (g.hom b) (x.hom a))
  exact (congrArg (valueAt x) (comodHom_apply (regular k H) g f)).trans (h (Coalgebra.comul f))

/-- The comodule of the representation of a comodule `M` has the coaction of `M`. -/
theorem toComod_ofComod_coact (M : Comod.{u, u, u} k H) (m : M) :
    ((Rep.toComod k H).obj ((Rep.ofComod k H).obj M)).coact m = M.coact m :=
  comm_comodHom_universalPoint M m

/-- The representation of the comodule of a representation `V` has the action of `V`. -/
theorem ofComod_toComod_act (V : Rep (AffineGroup.points k H)) (R : CommAlgCat.{u} k)
    (g : AffineGroup.Points k H R) (v : V) :
    ((Rep.ofComod k H).obj ((Rep.toComod k H).obj V)).act R g (1 ⊗ₜ v) = V.act R g (1 ⊗ₜ v) :=
  (comodHom_apply ((Rep.toComod k H).obj V) g v).trans (comm_lTensor_universalCoact V g v)

end

end Published2.GroupFunctor.ComoduleTest
