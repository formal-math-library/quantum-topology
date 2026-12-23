import Canon.StandardForms.AnySize.Algebras.Proofs.DualTriangle
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.LinearAlgebra.TensorProduct.Opposite

/-!
# The unit and the counit of an algebra and its opposite as framed edges

An algebra is a bimodule between the ground field and the algebra tensored with its opposite, in
both directions.  Finite separable algebras therefore give framed edges, and tensoring one of
them with a degenerate edge acts factor by factor.

## Main results

* `StandardForms.AnySize.Algebras.SepEdge.exists_unitEdge`, `exists_counitEdge`
* `StandardForms.AnySize.Algebras.SepEdge.exists_pairing_const`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MulOpposite Morita
open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

namespace SepEdge

variable {R : Type u} [Ring R] [Algebra k R] [Module.Finite k R]

/-- An algebra is a bimodule from the ground field to itself tensored with its opposite. -/
theorem exists_unitEdge (a b : SepPoint k) (εa : (sepAlg a).carrier ≃ₐ[k] k)
    (eb : R ⊗[k] Rᵐᵒᵖ ≃ₐ[k] (sepAlg b).carrier) :
    ∃ (E : SepEdge a b) (f : R ≃ₗ[k] E.car),
      ∀ x p q, E.ract (f x) (eb (p ⊗ₜ op q)) = f (q * x * p) := by
  let toBimod : (R ⊗[k] Rᵐᵒᵖ)ᵐᵒᵖ ≃ₐ[k] R ⊗[k] Rᵐᵒᵖ :=
    (Algebra.TensorProduct.opAlgEquiv k k R Rᵐᵒᵖ).symm.trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.opOp k R).symm).trans
        (Algebra.TensorProduct.comm k Rᵐᵒᵖ R))
  let s : Bimodule k (sepAlg a).carrier (sepAlg b).carrier R :=
    ⟨(Algebra.ofId k (Module.End k R)).comp εa.toAlgHom,
      (AlgHom.mulLeftRight k R).comp (toBimod.toAlgHom.comp (AlgHom.op eb.symm.toAlgHom)),
      fun x y z => by simp [Algebra.ofId_apply, map_smul]⟩
  obtain ⟨E, e, -, hr⟩ := exists_of_bimodule a b s
  refine ⟨E, e.symm, fun x p q => e.injective ?_⟩
  rw [hr, e.apply_symm_apply, e.apply_symm_apply]
  simp [s, toBimod]

/-- An algebra is a bimodule from its opposite tensored with itself to the ground field. -/
theorem exists_counitEdge (a b : SepPoint k) (ea : Rᵐᵒᵖ ⊗[k] R ≃ₐ[k] (sepAlg a).carrier)
    (εb : (sepAlg b).carrier ≃ₐ[k] k) :
    ∃ (E : SepEdge a b) (f : R ≃ₗ[k] E.car),
      ∀ q t y, E.lact (ea (op q ⊗ₜ t)) (f y) = f (t * y * q) := by
  let s : Bimodule k (sepAlg a).carrier (sepAlg b).carrier R :=
    ⟨(AlgHom.mulLeftRight k R).comp
        ((Algebra.TensorProduct.comm k Rᵐᵒᵖ R).toAlgHom.comp ea.symm.toAlgHom),
      ((Algebra.ofId k (Module.End k R)).comp (AlgEquiv.toOpposite k k).symm.toAlgHom).comp
        (AlgHom.op εb.toAlgHom),
      fun x y z => by simp [Algebra.ofId_apply, map_smul]⟩
  obtain ⟨E, e, hl, -⟩ := exists_of_bimodule a b s
  refine ⟨E, e.symm, fun q t y => e.injective ?_⟩
  rw [hl, e.apply_symm_apply, e.apply_symm_apply]
  simp [s]

omit [Module.Finite k R]

variable {g₀ g₁ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
  {x y : ((separableFunctor k).obj (2 : ℕ)).obj (op ⦋0⦌)}

/-- A framed edge over `⟨2⟩` with a degenerate side is the other side tensored with an algebra. -/
theorem exists_pairing_const (h : Labels.IsPartition
      (Labels.preimage g₀.hom.toFun g₀.hom.map_point (Labels.single (0 : Fin 1)))
      (Labels.preimage g₁.hom.toFun g₁.hom.map_point (Labels.single (0 : Fin 1)))
      (Labels.preimage g.hom.toFun g.hom.map_point (Labels.single (0 : Fin 1))))
    (F : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x y)
    {E₀ : SepEdge (pairPoint g₀ x) (pairPoint g₀ y)} (φ : pairPoint g₁ x ≅ pairPoint g₁ y)
    (h₀ : (F.map ((separableFunctor k).map g₀)).Rel E₀)
    (h₁ : (F.map ((separableFunctor k).map g₁)).Rel (FramedEdge.const φ))
    {X : Type u} [AddCommGroup X] [Module k X] (f : X ≃ₗ[k] E₀.car)
    (ex : R ≃ₐ[k] (sepAlg (pairPoint g₁ x)).carrier)
    (ey : R ≃ₐ[k] (sepAlg (pairPoint g₁ y)).carrier) (hφ : ∀ r, sepAlgEquiv φ (ex r) = ey r) :
    ∃ u : X →ₗ[k] R →ₗ[k] SepEdge.car (F.map ((separableFunctor k).map g)),
      Function.Bijective (TensorProduct.lift u) ∧
      (∀ a s m m' z, E₀.lact a (f m) = f m' →
        SepEdge.lact (F.map ((separableFunctor k).map g)) (pairProduct x h a (ex s)) (u m z) =
          u m' (s * z)) ∧
      ∀ b t m m' z, E₀.ract (f m) b = f m' →
        SepEdge.ract (F.map ((separableFunctor k).map g)) (u m z) (pairProduct y h b (ey t)) =
          u m' (z * t) := by
  obtain ⟨μ, hμ, hl, hr⟩ := exists_pairing h F h₀ h₁
  obtain ⟨ec, hcl, hcr⟩ := exists_linearEquiv_const φ
  let f₁ := ex.toLinearEquiv.trans ec
  refine ⟨μ.compl₁₂ f.toLinearMap f₁.toLinearMap, ?_, fun a s m m' z e => ?_,
    fun b t m m' z e => ?_⟩
  · rw [show TensorProduct.lift (μ.compl₁₂ f.toLinearMap f₁.toLinearMap) =
        TensorProduct.lift μ ∘ₗ (TensorProduct.congr f f₁).toLinearMap from
      TensorProduct.ext' fun m n => rfl]
    exact hμ.comp (TensorProduct.congr f f₁).bijective
  · refine (hl a (ex s) (f m) (ec (ex z))).trans ?_
    rw [e, hcl, ← map_mul]
    rfl
  · refine (hr (f m) (ec (ex z)) b (ey t)).trans ?_
    rw [e, hcr, ← hφ t, AlgEquiv.symm_apply_apply, ← map_mul]
    rfl

end SepEdge

end StandardForms.AnySize.Algebras
