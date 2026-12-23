/-
The adjunction of external tensor products and internal homs of representations.
-/
import Canon.Published2.GroupFunctor.InternalHom

/-!
# The tensor-hom adjunction for representations of a product

Let `G₁` and `G₂` be group functors over a field and `b` a finite-dimensional representation of
`G₂`.  The external tensor product with `b` is left adjoint to the internal hom from `b`.

## Main definitions

* `Published2.GroupFunctor.Rep.internalHomAdjunction b`: this adjunction.
-/

universe u

open CategoryTheory TensorProduct MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [Field k] {G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}} {b : Rep G₂}
  {a : Rep G₁} {X : Rep (G₁ ⊗ G₂)}

private theorem map_act (φ : ((externalProduct (fst G₁ G₂) (snd G₁ G₂)).flip.obj b).obj a ⟶ X)
    (R : CommAlgCat.{u} k) (g : (G₁ ⊗ G₂).obj R) (x : R ⊗[k] a) (y : R ⊗[k] b) :
    X.act R g ((Hom.toLinearMap φ).baseChange R (baseMul x y)) =
      (Hom.toLinearMap φ).baseChange R (baseMul (a.act R g.1 x) (b.act R g.2 y)) :=
  (LinearMap.congr_fun (φ.2 R g) (baseMul x y)).trans (congrArg _ (tensorObj_act
    ((restrict (fst G₁ G₂)).obj a) ((restrict (snd G₁ G₂)).obj b) R g x y))

private theorem curry_mem (φ : ((externalProduct (fst G₁ G₂) (snd G₁ G₂)).flip.obj b).obj a ⟶ X)
    (x : a) : TensorProduct.curry (Hom.toLinearMap φ) x ∈ homSnd b X := fun R h =>
  LinearMap.ext fun y => by
    have e : a.act R 1 (1 ⊗ₜ x) = 1 ⊗ₜ x := by rw [map_one, Module.End.one_apply]
    refine (congrArg (X.act R (((inr G₁ G₂).app R).hom h))
      (baseChange_curry (Hom.toLinearMap φ) x y)).trans ((map_act φ R _ _ y).trans ?_)
    exact (congrArg (fun t => (Hom.toLinearMap φ).baseChange R (baseMul t (b.act R h y))) e).trans
      (baseChange_curry (Hom.toLinearMap φ) x (b.act R h y)).symm

variable [Module.Finite k b]

private theorem internalHom_act (R : CommAlgCat.{u} k) (g : G₁.obj R) (y : R ⊗[k] homSnd b X) :
    homEval (homSnd b X) R (((internalHom b).obj X).act R g y) =
      X.act R (((inl G₁ G₂).app R).hom g) ∘ₗ homEval (homSnd b X) R y :=
  homEval_homEnd ..

/-- The morphism `x ↦ φ (x ⊗ -)`. -/
private def curryHom (φ : ((externalProduct (fst G₁ G₂) (snd G₁ G₂)).flip.obj b).obj a ⟶ X) :
    a ⟶ (internalHom b).obj X :=
  ⟨LinearMap.codRestrict (homSnd b X) (TensorProduct.curry (Hom.toLinearMap φ)) (curry_mem φ),
    fun R g => LinearMap.ext fun t => injective_homEval (homSnd b X) R (LinearMap.ext fun y => by
      have h : ∀ t : R ⊗[k] a, homEval (homSnd b X) R ((LinearMap.codRestrict (homSnd b X)
          (TensorProduct.curry (Hom.toLinearMap φ)) (curry_mem φ)).baseChange R t) y =
            (Hom.toLinearMap φ).baseChange R (baseMul t y) := fun t =>
        (homEval_baseChange _ t y).trans (congrArg (fun f => LinearMap.baseChange R f (baseMul t y))
          (TensorProduct.ext' fun _ _ => rfl))
      have e : b.act R 1 y = y := by rw [map_one, Module.End.one_apply]
      refine (LinearMap.congr_fun (internalHom_act R g _) y).trans
        ((congrArg (X.act R _) (h t)).trans ((map_act φ R _ t y).trans (Eq.trans ?_ (h _).symm)))
      exact congrArg (fun z => (Hom.toLinearMap φ).baseChange R (baseMul (a.act R g t) z)) e)⟩

/-- The morphism `x ⊗ y ↦ ψ x y`. -/
private def uncurryHom (ψ : a ⟶ (internalHom b).obj X) :
    ((externalProduct (fst G₁ G₂) (snd G₁ G₂)).flip.obj b).obj a ⟶ X :=
  ⟨TensorProduct.lift ((homSnd b X).subtype ∘ₗ Hom.toLinearMap ψ), fun R g =>
    hom_ext_baseMul fun x y => by
      have h : ∀ (x : R ⊗[k] a) (y : R ⊗[k] b), (TensorProduct.lift ((homSnd b X).subtype ∘ₗ
          Hom.toLinearMap ψ)).baseChange R (baseMul x y) =
            homEval (homSnd b X) R ((Hom.toLinearMap ψ).baseChange R x) y := fun x y =>
        (homEval_baseChange _ x y).symm
      have hg : X.act R g = X.act R (((inl G₁ G₂).app R).hom g.1) *
          X.act R (((inr G₁ G₂).app R).hom g.2) :=
        (congrArg (X.act R) (inl_mul_inr G₁ G₂ R g).symm).trans (map_mul ..)
      refine (congrArg (X.act R g) (h x y)).trans (Eq.trans ?_ (congrArg _ (tensorObj_act
        ((restrict (fst G₁ G₂)).obj a) ((restrict (snd G₁ G₂)).obj b) R g x y)).symm)
      rw [hg, Module.End.mul_apply]
      refine (congrArg (X.act R _) (LinearMap.congr_fun (act_comp_homEval R g.2 _) y)).trans ?_
      refine (LinearMap.congr_fun (internalHom_act R g.1 _) (b.act R g.2 y)).symm.trans ?_
      refine Eq.trans ?_ (h _ _).symm
      exact congrArg (fun t => homEval (homSnd b X) R t (b.act R g.2 y))
        (LinearMap.congr_fun (ψ.2 R g.1) x)⟩

variable (b) in
/-- The **adjunction of external tensor products and internal homs**: the morphisms from `a ⊗ b` to
`X` are the morphisms from `a` to the internal hom from `b` to `X`, where `φ` corresponds to the map
that sends `x` to `φ (x ⊗ -)`.

See more: egno-tensor-categories p.164
Convention: the module category is that of the representations of `G₁ × G₂`, on which the representations of `G₁` act by tensor products, and the first object is `b` with the trivial action of `G₁`. -/
def internalHomAdjunction :
    (externalProduct (fst G₁ G₂) (snd G₁ G₂)).flip.obj b ⊣ internalHom b :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := curryHom
          invFun := uncurryHom
          left_inv := fun _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
          right_inv := fun _ => hom_ext (LinearMap.ext fun _ => rfl) }
      homEquiv_naturality_left_symm := fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      homEquiv_naturality_right := fun _ _ => hom_ext (LinearMap.ext fun _ => rfl) }

end Published2.GroupFunctor.Rep
