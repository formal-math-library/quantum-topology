/-
Every handle space carries a handle cobordism.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Arc

/-!
# Decorating a handle space

The verticals at the circles which are not glued and the arc with its coupon have disjoint
neighbourhoods in a handle space, so together they are the graph of a handle cobordism.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.exists_handleGraph`.
* `BordismPresentation.ModularFunctor.exists_isHandle`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- **The graph of a handle**: in every handle space the verticals and the arc with a coupon form
a graph whose figure is that of a handle, read by the given map. -/
theorem IsHandleMap.exists_handleGraph (hq : IsHandleMap G X Y B q (1 / 4)) (lS : S.index → C)
    (l : T.index → C) (hl : ∀ j, lS (G.keep j) = l j) (f : lS a ⟶ (lS b)ᘁ) :
    ∃ K : CobordismGraph (S := X.decorate lS) (S' := Y.decorate l) B,
      K.figure = handleFigure X a b q (range G.keep) lS (1 / 4)
        (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f) := by
  obtain ⟨K₁, hK₁, hc₁⟩ := hq.exists_keepGraph lS l hl
  obtain ⟨K₂, hK₂, hc₂⟩ := hq.exists_arcGraph lS l f
  have hmarks : (X.decorate lS).marks ⊆
      (fun i => X.mark i (lS i)) '' range G.keep ∪ (fun i => X.mark i (lS i)) '' {a, b} := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ ({a, b} : Set S.index)
    · exact Or.inr ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i, G.range_keep.ge hi, rfl⟩
  obtain ⟨K, hK, hK'⟩ := CobordismGraph.exists_union_of_marks (S := X.decorate lS)
    (S' := Y.decorate l) hmarks subset_union_left K₁ K₂ fun h₁ h₂ x hx y hy e => by
      obtain ⟨j, z, hz, t, ht, e₁⟩ := hc₁ h₁ x hx
      obtain ⟨i, hi, w, hw, s, hs, e₂⟩ := hc₂ h₂ y hy
      obtain ⟨e₃, -⟩ := hq.eq_of_apply_eq (Ioo_subset_Icc_self ht) hs (Or.inl ht.2)
        (e₁.symm.trans (e.trans e₂))
      obtain ⟨e₄, -⟩ := X.disc_inj hz hw e₃
      have hj : G.keep j ∈ ({a, b} : Set S.index)ᶜ := G.range_keep ▸ mem_range_self j
      exact hj (e₄ ▸ hi)
  rw [hK₁] at hK hK'
  rw [hK₂] at hK hK'
  refine ⟨K, Prod.ext (hK.trans ?_) (hK'.trans ?_)⟩
  · exact (union_assoc _ _ _).symm
  · exact (union_assoc _ _ _).symm

/-- **Every handle space carries a handle cobordism**, for every morphism of the colours at the
feet: its space is equivalent to the given one, and its figure is read there by the given map. -/
theorem exists_isHandle (hq : IsHandleMap G X Y B q (1 / 4)) {lS : S.index → C} {l : T.index → C}
    {V V' : C} (hV : lS a = V) (hV' : lS b = V') (hl : ∀ j, lS (G.keep j) = l j) (f : V ⟶ V'ᘁ) :
    ∃ W : DecoratedCobordism (X.decorate lS) (Y.decorate l),
      (∃ ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
        CGP.IsBordismEquiv W.toBordismB B ψ ∧ W.weight = 0 ∧
          W.graph.figure.map ψ = handleFigure X a b q (range G.keep) lS (1 / 4)
            (RibbonDiagramB.coupon (.of (V, true)) (.of (V', false)) f)) ∧
      IsHandle G X Y (RibbonDiagramB.coupon (.of (V, true)) (.of (V', false)) f) W := by
  subst hV hV'
  obtain ⟨K, hfig⟩ := hq.exists_handleGraph lS l hl f
  refine ⟨⟨B, K, 0⟩, ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl B, rfl, ?_⟩,
    rfl, rfl, hl, rfl, q, hq, hfig⟩
  rw [Diffeomorph.coe_refl, BordismFigure.map_id_eq]
  exact hfig

end BordismPresentation.ModularFunctor

end
