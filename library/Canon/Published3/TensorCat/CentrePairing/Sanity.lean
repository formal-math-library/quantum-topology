import Canon.Lemmas.Center.InductionCoend
import Canon.Lemmas.PrTensor.VectProduct
import Canon.PrTensor.CentralProduct
import Canon.Published3.TensorCat.CentrePairing
import Canon.TensorCat.ProdBraided

/-!
# Tests for the functor from the centres of two tensor categories to the centre of their product

* The half-braiding of `z ⊠ w` with `c ⊠ d` is the pair of half-braidings, which determines it.
* The monoidal structure is that of the product, and the functor is braided.
* The central functor of a product of central algebras factors through it.
* For vector spaces it is the tensor product.
* For braided tensor categories it carries the central objects given by the two braidings to the
  central object given by the braiding of the product.
-/

namespace Published3.CentrePairing

universe u

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] pairBraiding

variable {k : Type u} [Field k]

section Values

variable {C D E : TensCat k} (T : TensCat.Product C D E)

/-- The underlying object of the image of `(z, w)` is `z ⊠ w`. -/
theorem comp_forget :
    (centrePairing T).toFunctor ⋙ Center.forget E.carrier =
      (Center.forget C.carrier).prod (Center.forget D.carrier) ⋙ T.functor :=
  rfl

/-- The half-braiding of `z ⊠ w` with `c ⊠ d` is the pair of the half-braidings of `z` with `c` and
of `w` with `d`. -/
theorem halfBraiding_hom (z : Center C.carrier) (w : Center D.carrier) (c : C.carrier)
    (d : D.carrier) :
    (((centrePairing T).toFunctor.obj (z, w)).2.β (T.functor.obj (c, d))).hom =
      μ T.functor (z.1, w.1) (c, d) ≫
        T.functor.map (Prod.mkHom (z.2.β c).hom (w.2.β d).hom) ≫
          δ T.functor (c, d) (z.1, w.1) :=
  congrArg Iso.hom (boxHalfBraiding_app T (z, w) (c, d))

/-- These values determine the half-braiding of `z ⊠ w`. -/
theorem halfBraiding_unique (z : Center C.carrier) (w : Center D.carrier)
    (h : HalfBraiding (T.functor.obj (z.1, w.1)))
    (hh : ∀ c d, (h.β (T.functor.obj (c, d))).hom = μ T.functor (z.1, w.1) (c, d) ≫
      T.functor.map (Prod.mkHom (z.2.β c).hom (w.2.β d).hom) ≫ δ T.functor (c, d) (z.1, w.1))
    (e : E.carrier) : h.β e = ((centrePairing T).toFunctor.obj (z, w)).2.β e := by
  ext
  have H := T.comm_of_app h (boxHalfBraiding T (z, w)) (𝟙 _) (fun y => by
    rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      hh y.1 y.2]
    exact halfBraiding_hom T z w y.1 y.2) e
  rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id] at H
  exact H.symm

/-- The isomorphism `(z ⊠ w) ⊗ (z' ⊠ w') ≅ (z ⊗ z') ⊠ (w ⊗ w')` is that of the product `C ⊠ D`. -/
theorem tensor_eq (Z W : Center C.carrier × Center D.carrier) :
    (μ (centrePairing T).toFunctor Z W).f = μ T.functor (Z.1.1, Z.2.1) (W.1.1, W.2.1) :=
  boxFunctor_μ T Z W

/-- The functor is braided for the componentwise braiding of `Z(C) × Z(D)`. -/
theorem isProdBraided : TensorCat.IsProdBraided (centrePairing T).toFunctor := fun X X' Y Y' =>
  (boxFunctorBraided T).braided (X, Y) (X', Y')

end Values

section CentralAlgebras

variable {X X' XX Y Y' YY : BrTensCat k} {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
  {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY} {E : CentralAlg XX YY}

/-- The central functor of a product of central algebras is the product of their central functors
followed by the functor from the product of the centres to the centre of the product. -/
theorem exists_iso_product (P : CentralAlg.Product C C' PX PY E)
    (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier) :
    ∃ e : (centrePairing P.toProduct).toFunctor.obj (C.functor.obj p, C'.functor.obj p') ≅
        E.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)),
      e.hom.f = (P.centralIso p p').hom := by
  let f : (centrePairing P.toProduct).toFunctor.obj (C.functor.obj p, C'.functor.obj p') ⟶
      E.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) :=
    ⟨(P.centralIso p p').hom, fun q => P.toProduct.comm_of_app _ _ _ (fun y => by
      refine (P.centralIso_halfBraiding p p' y.1 y.2).trans ?_
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      rw [Category.assoc]
      exact (halfBraiding_hom P.toProduct _ _ y.1 y.2).symm) q⟩
  have : IsIso f.f := (P.centralIso p p').isIso_hom
  exact ⟨Center.isoMk f, rfl⟩

end CentralAlgebras

/-- For vector spaces, whose product is given by the tensor product, the pair of central objects
`V` and `W` goes to `V ⊗ W`. -/
theorem vect_obj (V W : Center (ModuleCat.{u} k)) :
    ((centrePairing (PrTensorLemmas.vectProduct k)).toFunctor.obj (V, W)).1 = V.1 ⊗ W.1 :=
  rfl

/-- For braided tensor categories `A` and `B` with product `Q`, the central objects given by the
braidings at `a` and `b` have as product the central object given by the braiding at `a ⊠ b`. -/
theorem obj_ofBraided {A B Q : BrTensCat k} (P : BrTensCat.Product A B Q) (a : A.carrier)
    (b : B.carrier) :
    (centrePairing (C := A.toTensCat) (D := B.toTensCat) (E := Q.toTensCat)
        { functor := P.functor, monoidal := P.monoidal,
          isDeligneKellyProduct := P.isDeligneKellyProduct }).toFunctor.obj
      ((Center.ofBraided A.carrier).obj a, (Center.ofBraided B.carrier).obj b) =
        (Center.ofBraided Q.carrier).obj (P.functor.obj (a, b)) := by
  refine congrArg (Sigma.mk _) (CenterInduction.halfBraiding_ext fun e =>
    congrArg Iso.hom (halfBraiding_unique _ _ _ _ (fun x y => ?_) e).symm)
  have h : (β_ (P.functor.obj (a, b)) (P.functor.obj (x, y))).hom =
      (μ P.functor (a, b) (x, y) ≫ P.functor.map (Prod.mkHom (β_ a x).hom (β_ b y).hom)) ≫
        δ P.functor (x, y) (a, b) := by
    rw [P.isProdBraided a x b y, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  exact h.trans (Category.assoc _ _ _)

end Published3.CentrePairing
