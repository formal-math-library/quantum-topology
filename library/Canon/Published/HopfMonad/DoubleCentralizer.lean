/-
The centralizer of the category of modules of a Hopf algebra, in terms of the Drinfeld double.
-/
import Canon.Lemmas.Links.HopfMonad.DoubleCoend

/-!
# The centralizer of the modules of a Hopf algebra

Let `H` be a finite-dimensional Hopf algebra over a field.

* `Published.HopfMonad.doubleLeg`: the universal dinatural transformation
  `Y ⊗ X ⊗ Y∨ ⟶ D(H) ⊗_H X`.
* `Published.HopfMonad.doubleCentralizer`: the representation `D(H) ⊗_H X` is the coend of
  `Y ⊗ X ⊗ Y∨`.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct Limits
open Hopf Hopf.FDRep Hopf.DrinfeldDouble

namespace Published.HopfMonad

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

attribute [local instance] FDRep.rigidCategory MonoidalOpposite.rightRigidCategory

/-- The universal dinatural transformation `Y ⊗ X ⊗ Y∨ ⟶ D(H) ⊗_H X`, which sends `y ⊗ x ⊗ f` to
`f(· y) ⊗ x` for the matrix coefficient `f(· y)`, a linear form on `H`. -/
def doubleLeg (X Y : FDRep k H) : Y ⊗ X ⊗ (ᘁY : FDRep k H) ⟶ (doubleMonad k H).obj X :=
  ⟨TensorProduct.lift (inducedMk _ X ∘ₗ dualInclusion k H ∘ₗ matrixCoeff Y.ρ) ∘ₗ
      (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.comm k X.V (Module.Dual k Y.V)).toLinearMap.lTensor Y.V,
    mem_intertwiners_of_tmul fun _ _ _ => rfl⟩

/-- The family is dinatural. -/
theorem doubleLeg_dinatural (X : FDRep k H) ⦃Y Z : FDRep k H⦄ (g : Y ⟶ Z) :
    g ▷ (X ⊗ (ᘁZ : FDRep k H)) ≫ doubleLeg X Z = Y ◁ X ◁ (ᘁg) ≫ doubleLeg X Y :=
  hom_ext (TensorProduct.ext (LinearMap.ext fun y => TensorProduct.ext' fun x f =>
    congrArg (fun F => inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X
      (dualInclusion k H F) x) (matrixCoeff_dinatural g y f)))

/-- The family is universal. -/
theorem existsUnique_doubleLeg_comp {X W : FDRep k H}
    (w : ∀ Y : FDRep k H, Y ⊗ X ⊗ (ᘁY : FDRep k H) ⟶ W)
    (hw : ∀ ⦃Y Z : FDRep k H⦄ (g : Y ⟶ Z),
      g ▷ (X ⊗ (ᘁZ : FDRep k H)) ≫ w Z = Y ◁ X ◁ (ᘁg) ≫ w Y) :
    ∃! h : (doubleMonad k H).obj X ⟶ W, ∀ Y, doubleLeg X Y ≫ h = w Y := by
  let d : ((doubleMonad k H).obj X).V →ₗ[k] W.V := (w (leftRegular k H)).1 ∘ₗ
    TensorProduct.mk k H _ 1 ∘ₗ (TensorProduct.comm k (Module.Dual k H) X.V).toLinearMap ∘ₗ
      (doubleEquiv X).toLinearMap
  have hc (Y) : d ∘ₗ (doubleLeg X Y).1 = (w Y).1 :=
    TensorProduct.ext (LinearMap.ext fun y => TensorProduct.ext' fun x f =>
      (congrArg (fun t => (w (leftRegular k H)).1 ((1 : H) ⊗ₜ[k] TensorProduct.comm k _ _ t))
        (doubleEquiv_dualInclusion (matrixCoeff Y.ρ (y ⊗ₜ[k] f)) x)).trans
          (val_tmul_eq_leftRegular hw Y y x f).symm)
  have hr (f : Module.Dual k H) (x : X.V) :
      (doubleLeg X (leftRegular k H)).1 ((1 : H) ⊗ₜ[k] (x ⊗ₜ[k] f)) =
        inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X (dualInclusion k H f) x :=
    congrArg (fun F => inducedMk _ X (dualInclusion k H F) x) (matrixCoeff_lmul_one_tmul f)
  have hs : Function.Surjective (doubleLeg X (leftRegular k H)).1 := by
    let N := LinearMap.range (doubleLeg X (leftRegular k H)).1
    have h : N.mkQ = 0 := doubleMonad_ext fun f x =>
      (Submodule.Quotient.mk_eq_zero N).2 ⟨(1 : H) ⊗ₜ[k] (x ⊗ₜ[k] f), hr f x⟩
    exact LinearMap.range_eq_top.1 (N.ker_mkQ.symm.trans (by rw [h, LinearMap.ker_zero]))
  refine ⟨⟨d, isRepHom_of_comp_surjective _ hs (w (leftRegular k H)) (hc _)⟩,
    fun Y => hom_ext (hc Y), fun h hh => hom_ext (doubleMonad_ext fun f x => ?_)⟩
  rw [← hr]
  exact LinearMap.congr_fun ((congrArg Subtype.val (hh (leftRegular k H))).trans (hc _).symm) _

variable (k H) in
/-- The *centralizer* of the category of finite-dimensional modules of `H`: for every module `X` the
coend of `Y ⊗ X ⊗ Y∨` is `D(H) ⊗_H X`.

See more: bruguieres-virelizier-quantum-double-hopf p.49
See more: bruguieres-virelizier-quantum-double-hopf p.50
Convention: the source has right modules `M`, for which the coend of `∨Y ⊗ M ⊗ Y` is `M ⊗ Z(H) = M ⊗_H D(H)`; left modules reverse both sides, so that this is a centralizer of the monoidal opposite category. -/
def doubleCentralizer : Centralizer (FDRep k H)ᴹᵒᵖ where
  cowedge X := Cowedge.mk (mop ((doubleMonad k H).obj X.unmop))
    (fun Y => (doubleLeg X.unmop Y.unmop).mop) (mop_dinatural (doubleLeg_dinatural X.unmop))
  isColimit _ := Multicofork.IsColimit.mk _
    (fun E => (existsUnique_doubleLeg_comp _ (cowedge_mop_dinatural E)).choose.mop)
    (fun E Y => Quiver.Hom.unmop_inj
      ((existsUnique_doubleLeg_comp _ (cowedge_mop_dinatural E)).choose_spec.1 Y.unmop))
    (fun E m hm => Quiver.Hom.unmop_inj
      ((existsUnique_doubleLeg_comp _ (cowedge_mop_dinatural E)).choose_spec.2 m.unmop fun Y =>
        congrArg Quiver.Hom.unmop (hm (mop Y))))

end Published.HopfMonad
