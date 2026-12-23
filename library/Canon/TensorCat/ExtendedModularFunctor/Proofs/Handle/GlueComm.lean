/-
The field of two gluings in either order of the modular functor of a field theory.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Comm
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueLinear

/-!
# The gluing maps of two disjoint pairs of circles commute

The gluing morphisms of two disjoint pairs of circles, made in either order, compose to the same
morphism between the chosen models, so the linear maps of the gluings commute.

## Main results

* `BordismPresentation.ModularFunctor.glueMor_comm`.
* `BordismPresentation.ModularFunctor.GraphTheory.glueMap_comm`.
-/

open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S₁ S₂ T : ParametrizedSurface} {a b c d : S.index} {c₁ d₁ : S₁.index} {a₂ b₂ : S₂.index}
  {G₁ : Gluing S a b S₁} {G₁₂ : Gluing S₁ c₁ d₁ T} {G₂ : Gluing S c d S₂}
  {G₂₁ : Gluing S₂ a₂ b₂ T}

/-- **The gluing morphisms of two disjoint pairs of circles commute.** -/
theorem glueMor_comm (hc : G₁.keep c₁ = c) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a)
    (hb : G₂.keep b₂ = b) (hkeep : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hfun : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    {lS : S.index → C} {l₁ : S₁.index → C} {l₂ : S₂.index → C} {l : T.index → C} {p q p' q' : C}
    (hpa : lS a = p) (hqb : lS b = q) (hl₁ : ∀ j, lS (G₁.keep j) = l₁ j)
    (hpc₁ : l₁ c₁ = p') (hqd₁ : l₁ d₁ = q') (hl₁₂ : ∀ j, l₁ (G₁₂.keep j) = l j)
    (hpc : lS c = p') (hqd : lS d = q') (hl₂ : ∀ j, lS (G₂.keep j) = l₂ j)
    (hpa₂ : l₂ a₂ = p) (hqb₂ : l₂ b₂ = q) (hl₂₁ : ∀ j, l₂ (G₂₁.keep j) = l j)
    (e : q ⊗ p ⟶ 𝟙_ C) (e' : q' ⊗ p' ⟶ 𝟙_ C) :
    glueMor G₁ hpa hqb hl₁ e ≫ glueMor G₁₂ hpc₁ hqd₁ hl₁₂ e' =
      glueMor G₂ hpc hqd hl₂ e' ≫ glueMor G₂₁ hpa₂ hqb₂ hl₂₁ e := by
  obtain ⟨Y₁, W₁, hW₁⟩ := exists_handle (swapGluing G₁) (model S) hqb hpa hl₁ (mate e)
  obtain ⟨Y, W₁₂, hW₁₂⟩ := exists_handle (swapGluing G₁₂) Y₁ hqd₁ hpc₁ hl₁₂ (mate e')
  obtain ⟨Y₂, W₂, hW₂⟩ := exists_handle (swapGluing G₂) (model S) hqd hpc hl₂ (mate e')
  obtain ⟨Y', W₂₁, hW₂₁⟩ := exists_handle (swapGluing G₂₁) Y₂ hqb₂ hpa₂ hl₂₁ (mate e)
  rw [← glueMor_eq G₁ hpa hqb hl₁ e hW₁, ← glueMor_eq G₁₂ hpc₁ hqd₁ hl₁₂ e' hW₁₂,
    ← glueMor_eq G₂ hpc hqd hl₂ e' hW₂, ← glueMor_eq G₂₁ hpa₂ hqb₂ hl₂₁ e hW₂₁]
  exact glueClass_comm (G₁ := swapGluing G₁) (G₁₂ := swapGluing G₁₂) (G₂ := swapGluing G₂)
    (G₂₁ := swapGluing G₂₁) hd hc hb ha hkeep hfun hW₁ hW₁₂ hW₂ hW₂₁ hW₁.carriesLagrangians
    hW₂.carriesLagrangians (model T)

variable [Preadditive C] [Linear ℂ C]

namespace GraphTheory

variable (Th : GraphTheory C)

omit [Linear ℂ C] in
/-- **Gluings at two disjoint pairs of circles may be made in either order.** -/
theorem glueMap_comm (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T) (G₂ : Gluing S c d S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (hc : G₁.keep c₁ = c) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a)
    (hb : G₂.keep b₂ = b) (hkeep : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hfun : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (l : T.index → SimpleClass C) (p q p' q' : SimpleClass C) (e : q.out ⊗ p.out ⟶ 𝟙_ C)
    (e' : q'.out ⊗ p'.out ⟶ 𝟙_ C)
    (hl : glueLab G₁ p q (glueLab G₁₂ p' q' l) = glueLab G₂ p' q' (glueLab G₂₁ p q l))
    (x : Th.space S (glueLab G₁ p q (glueLab G₁₂ p' q' l))) :
    Th.glueMap G₁₂ l p' q' e' (Th.glueMap G₁ _ p q e x) =
      Th.glueMap G₂₁ l p q e (Th.glueMap G₂ _ p' q' e' (congrLab (Th.space S) hl x)) := by
  rw [Th.congrLab_space hl x]
  have comp : ∀ {A B D : Cob (cobordismLaws C)} (φ : A ⟶ B) (ψ : B ⟶ D) (y : Th.functor.obj A),
      Th.functor.map (φ ≫ ψ) y = Th.functor.map ψ (Th.functor.map φ y) := fun φ ψ y => by
    rw [Functor.map_comp]
    rfl
  have key : ∀ {L : S.index → SimpleClass C}
      (h : glueLab G₁ p q (glueLab G₁₂ p' q' l) = L) (hpc : (L c).out = p'.out)
      (hqd : (L d).out = q'.out) (hj : ∀ j, (L (G₂.keep j)).out = (glueLab G₂₁ p q l j).out),
      glueMor G₁ (lS := fun i => (glueLab G₁ p q (glueLab G₁₂ p' q' l) i).out)
          (l := fun j => (glueLab G₁₂ p' q' l j).out)
          (congrArg SimpleClass.out (Labels.glueLab_fst G₁ p q _))
          (congrArg SimpleClass.out (Labels.glueLab_snd G₁ p q _))
          (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G₁ p q _ j)) e ≫
        glueMor G₁₂ (congrArg SimpleClass.out (Labels.glueLab_fst G₁₂ p' q' l))
          (congrArg SimpleClass.out (Labels.glueLab_snd G₁₂ p' q' l))
          (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G₁₂ p' q' l j)) e' =
        eqToHom (congrArg (labelObj S) h) ≫
          glueMor G₂ (lS := fun i => (L i).out) (l := fun j => (glueLab G₂₁ p q l j).out)
            hpc hqd hj e' ≫
          glueMor G₂₁ (congrArg SimpleClass.out (Labels.glueLab_fst G₂₁ p q l))
            (congrArg SimpleClass.out (Labels.glueLab_snd G₂₁ p q l))
            (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G₂₁ p q l j)) e := by
    rintro _ rfl hpc hqd hj
    rw [eqToHom_refl]
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact glueMor_comm hc hd ha hb hkeep hfun _ _ _ _ _ _ _ _ _ _ _ _ e e'
  have h := congrArg (fun φ => Th.functor.map φ x) (key hl
    (congrArg SimpleClass.out (Labels.glueLab_fst G₂ p' q' _))
    (congrArg SimpleClass.out (Labels.glueLab_snd G₂ p' q' _))
    fun j => congrArg SimpleClass.out (Labels.glueLab_keep G₂ p' q' _ j))
  exact ((comp _ _ x).symm.trans h).trans ((comp _ _ x).trans (comp _ _ _))

end GraphTheory

end BordismPresentation.ModularFunctor

end
