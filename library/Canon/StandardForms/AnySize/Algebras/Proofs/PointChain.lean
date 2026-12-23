import Canon.StandardForms.AnySize.Algebras.Proofs.Vertex
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The chains of an algebra

An algebra gives a chain all of whose carriers are the algebra and all of whose compositions are
the multiplication.  With no steps this is the object of the algebra; the maps between two chains
with no steps are the isomorphisms of their algebras.

## Main definitions and results

* `StandardForms.AnySize.Algebras.constChain A p`: the constant chain of `p` steps at `A`.
* `StandardForms.AnySize.Algebras.constChainEquiv`: its algebra at every vertex is `A`.
* `StandardForms.AnySize.Algebras.pointIso`: an isomorphism of algebras gives one of the chains with
  no steps.
-/

universe u

open CategoryTheory Simplicial Opposite Morita

noncomputable section

namespace StandardForms.AnySize.Algebras

variable {k : Type u} [Field k]

section Const

variable (A : Alg2.{u} k)

/-- The chain of `p` steps constant at an algebra. -/
def constChain (p : ℕ) : Chain k p where
  car _ _ _ := ModuleCat.of k A.carrier
  one _ := (1 : A.carrier)
  comp _ _ := LinearMap.mul k A.carrier
  one_comp _ := one_mul (M := A.carrier)
  comp_one _ := mul_one (M := A.carrier)
  assoc _ _ _ := mul_assoc (G := A.carrier)
  balanced _ _ := isBalanced_of_left_unit _ _ (1 : A.carrier) one_mul one_mul mul_assoc

/-- The algebra at a vertex of the constant chain at `A` is `A`. -/
def constChainEquiv {p : ℕ} (i : Fin (p + 1)) :
    A.carrier ≃ₐ[k] ((constChain A p).vertexAlg i).carrier :=
  AlgEquiv.ofLinearEquiv (LinearEquiv.refl k A.carrier) rfl fun _ _ => rfl

end Const

/-- A map of chains with no steps given by an isomorphism of their algebras. -/
def pointHom {C D : Chain k 0} (e : (C.vertexAlg 0).carrier ≃ₐ[k] (D.vertexAlg 0).carrier) :
    C ⟶ D where
  app {i j} hij := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact
      { toFun := fun x => e x
        map_add' := fun x y => map_add e x y
        map_smul' := fun c x => map_smul e c x }
  map_one i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact map_one e
  map_comp {i j l} hij hjl x y := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    obtain rfl : l = 0 := Fin.fin_one_eq_zero l
    exact e.map_mul' x y
  bijective i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact e.bijective

/-- Two maps of chains with no steps that agree on the algebra are equal. -/
theorem point_hom_ext {C D : Chain k 0} {f g : C ⟶ D}
    (h : ∀ x, Chain.Hom.app f (le_refl (0 : Fin 1)) x = Chain.Hom.app g (le_refl (0 : Fin 1)) x) :
    f = g :=
  Chain.hom_ext fun i j _ x => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact h x

/-- An isomorphism of algebras gives an isomorphism of the chains with no steps. -/
def pointIso {C D : Chain k 0} (e : (C.vertexAlg 0).carrier ≃ₐ[k] (D.vertexAlg 0).carrier) :
    C ≅ D where
  hom := pointHom e
  inv := pointHom e.symm
  hom_inv_id := point_hom_ext fun x => e.symm_apply_apply x
  inv_hom_id := point_hom_ext fun x => e.apply_symm_apply x

end StandardForms.AnySize.Algebras
