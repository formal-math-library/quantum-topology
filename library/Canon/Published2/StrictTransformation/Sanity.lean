import Canon.HigherCat.CoherentNat.Sanity
import Canon.Published2.StrictTransformation

/-!
# Tests of the comparison map from strict to coherent transformations

The comparison map sends the vertex of a natural transformation to the coherent transformation
that it gives, has constant homotopies, respects the values of a simplex at the objects of the
index category and is injective.  It is not surjective over the ordered set `{0 < 1}`.
-/

namespace Published2.StrictTransformation.Test

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Enriched.FunctorCategory HigherCat

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}

/-- The vertex of `Map(F, G)` given by a natural transformation goes to the coherent
transformation given by it. -/
theorem toCoherent_homEquiv (α : F ⟶ G) :
    (toCoherent F G).app (op ⦋0⦌) ((homEquiv SSet.{u} α).app (op ⦋0⦌) PUnit.unit) =
      coherentNat.ofNatTrans α := by
  refine Subtype.ext ?_
  funext n σ
  ext l ⟨x, t, s⟩
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (homEquiv_apply_π SSet.{u} α σ.right) (op ⦋0⦌)) PUnit.unit
  exact ConcreteCategory.congr_hom (Functor.HomObj.congr_app h l
    (SSet.stdSimplex.objEquiv s).op) ((F.map σ.hom).app l x)

/-- The homotopies of a strict transformation are constant. -/
theorem toCoherent_const (Δ : SimplexCategoryᵒᵖ) (φ : (enrichedHom SSet.{u} F G).obj Δ) {n : ℕ}
    (σ : ComposableArrows D n) (l : SimplexCategoryᵒᵖ) (x : (F.obj σ.left).obj l)
    (t t' : (Δ[n] : SSet.{u}).obj l) (s : (SSet.stdSimplex.obj Δ.unop).obj l) :
    (((toCoherent F G).app Δ φ).1 n σ).app l ⟨x, t, s⟩ =
      (((toCoherent F G).app Δ φ).1 n σ).app l ⟨x, t', s⟩ :=
  rfl

private theorem map_hom_mk₀ (d : D) (l : SimplexCategoryᵒᵖ) (y : (F.obj d).obj l) :
    (F.map (ComposableArrows.mk₀ d).hom).app l y = y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id d) l) y

/-- The value at a vertex `x` of `F(d)` of the coherent transformation of a simplex `φ` of
`Map(F, G)` is the value of `φ` at `d` and at the degenerate simplex on `x`. -/
theorem evalAt_toCoherent (d : D) (x : F.obj d _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
    (φ : (enrichedHom SSet.{u} F G).obj Δ) :
    (coherentNat.evalAt d x).app Δ ((toCoherent F G).app Δ φ) =
      ((enrichedHomπ SSet.{u} F G d).app Δ φ).app Δ (𝟙 Δ)
        ((F.obj d).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x) := by
  refine (congrArg (fun y => ((enrichedHomπ SSet.{u} F G d).app Δ φ).app Δ
    (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 Δ.unop))).op y)
      (map_hom_mk₀ d Δ _)).trans ?_
  rw [Equiv.apply_symm_apply]
  rfl

/-- Distinct simplices of `Map(F, G)` give distinct families of coherent transformations. -/
theorem toCoherent_injective (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((toCoherent F G).app Δ) := by
  intro φ ψ h
  have h1 : ∀ d, (enrichedHomπ SSet.{u} F G d).app Δ φ =
      (enrichedHomπ SSet.{u} F G d).app Δ ψ := by
    intro d
    refine Functor.functorHom_ext fun l s => ?_
    ext x
    have h2 : ∀ χ : (enrichedHom SSet.{u} F G).obj Δ,
        ((enrichedHomπ SSet.{u} F G d).app Δ χ).app l
          (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm s.unop)).op
            ((F.map (ComposableArrows.mk₀ d).hom).app l x) =
        ((enrichedHomπ SSet.{u} F G d).app Δ χ).app l s x := fun χ => by
      rw [Equiv.apply_symm_apply, map_hom_mk₀]
      rfl
    exact (h2 φ).symm.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrFun (congrFun (congrArg Subtype.val h) 0) (ComposableArrows.mk₀ d)) l)
        (⟨x, SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const _ _ 0),
          SSet.stdSimplex.objEquiv.{u}.symm s.unop⟩ :
            (F.obj d ⊗ Δ[0] ⊗ SSet.stdSimplex.obj Δ.unop).obj l)).trans (h2 ψ))
  refine SSet.yonedaEquiv.symm.injective (Limits.end_.hom_ext fun d => ?_)
  have h3 : ∀ χ : (enrichedHom SSet.{u} F G).obj Δ,
      SSet.yonedaEquiv.symm χ ≫ enrichedHomπ SSet.{u} F G d =
        SSet.yonedaEquiv.symm ((enrichedHomπ SSet.{u} F G d).app Δ χ) := fun χ =>
    SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  exact (h3 φ).trans ((congrArg SSet.yonedaEquiv.symm (h1 d)).trans (h3 ψ).symm)

/-- Over the ordered set `{0 < 1}` the comparison map is not surjective: a coherent transformation
from the point to the nerve of `{0 < 1}` may take different values at the two objects. -/
theorem toCoherent_not_surjective :
    ¬ Function.Surjective ((toCoherent ((Functor.const (Fin 2)).obj (Δ[0] : SSet.{0}))
      ((Functor.const (Fin 2)).obj (nerve (Fin 2)))).app (op ⦋0⦌)) := by
  intro h
  obtain ⟨φ, hφ⟩ := CoherentNatSanity.exists_not_ofNatTrans
  obtain ⟨v, rfl⟩ := h φ
  refine hφ ((homEquiv SSet.{0}).symm (SSet.const v)) ?_
  rw [← toCoherent_homEquiv, Equiv.apply_symm_apply]
  have hv : (SSet.const (X := 𝟙_ SSet.{0}) v).app (op ⦋0⦌) PUnit.unit = v := by
    change (enrichedHom SSet.{0} _ _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact congrArg _ hv.symm

end Published2.StrictTransformation.Test
