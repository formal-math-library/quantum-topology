/-
Gluing maps and cutting maps in a commuting square of gluings.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Diagonal
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Square
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Retarget

/-!
# Gluing and cutting exchange

In a commuting square of gluings, gluing and then cutting is cutting and then gluing: for the
morphisms between the chosen models, and so for the linear maps of a field theory.

## Main results

* `BordismPresentation.ModularFunctor.coglueMor_comp_glueMor`.
* `BordismPresentation.ModularFunctor.GraphTheory.hasExchange`.
-/

open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {U S₁ S₂ T : ParametrizedSurface} {a c b d : U.index} {b₁ d₁ : S₁.index}
  {a₂ c₂ : S₂.index} {G₁ : Gluing U a c S₁} {G₁₂ : Gluing S₁ b₁ d₁ T} {G₂ : Gluing U b d S₂}
  {G₂₁ : Gluing S₂ a₂ c₂ T} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

variable [Limits.HasZeroMorphisms C]

/-- **Cutting and then gluing is gluing and then cutting**, in a commuting square of gluings. -/
theorem coglueMor_comp_glueMor (hb : G₁.keep b₁ = b) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a)
    (hc : G₂.keep c₂ = c) (hkeep : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hfun : ∀ x ∈ U.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    {lU : U.index → C} {l₁ : S₁.index → C} {l₂ : S₂.index → C} {l : T.index → C} {p q p' q' : C}
    (hUa : lU a = p') (hUc : lU c = q') (hU₁ : ∀ j, lU (G₁.keep j) = l₁ j)
    (hUb : lU b = p) (hUd : lU d = q) (hU₂ : ∀ j, lU (G₂.keep j) = l₂ j)
    (h₁b : l₁ b₁ = p) (h₁d : l₁ d₁ = q) (h₁ : ∀ k, l₁ (G₁₂.keep k) = l k)
    (h₂a : l₂ a₂ = p') (h₂c : l₂ c₂ = q') (h₂ : ∀ k, l₂ (G₂₁.keep k) = l k)
    (e : q ⊗ p ⟶ 𝟙_ C) (f : p'ᘁ ⟶ q') :
    coglueMor G₁ hUa hUc hU₁ f ≫ glueMor G₂ hUb hUd hU₂ e =
      glueMor G₁₂ h₁b h₁d h₁ e ≫ coglueMor G₂₁ h₂a h₂c h₂ f := by
  obtain ⟨Y₁, W₁, hW₁⟩ := exists_cohandle (swapGluing G₁) (model U) hUc hUa hU₁ f
  obtain ⟨Y₂, W₂, hW₂⟩ := exists_handle (swapGluing G₂) (model U) hUd hUb hU₂ (mate e)
  obtain ⟨Y, W₁₂, hW₁₂⟩ := exists_handle (swapGluing G₁₂) (model S₁) h₁d h₁b h₁ (mate e)
  obtain ⟨_, _, _, hr⟩ := exists_isHandleMap (swapGluing G₂₁) (model S₂)
  obtain ⟨B, r, hr⟩ := hr.exists_retarget Y
  obtain ⟨W₂₁, -, hW₂₁⟩ := exists_isCohandle hr h₂c h₂a h₂ f
  rw [← coglueMor_eq G₁ hUa hUc hU₁ f hW₁, ← glueMor_eq G₂ hUb hUd hU₂ e hW₂,
    ← glueMor_eq G₁₂ h₁b h₁d h₁ e hW₁₂, ← coglueMor_eq G₂₁ h₂a h₂c h₂ f hW₂₁]
  have h := IsCohandle.exchange (G₁ := swapGluing G₁) (G₁₂ := swapGluing G₁₂)
    (G₂ := swapGluing G₂) (G₂₁ := swapGluing G₂₁) hkeep hfun hd hb hc ha hW₁ hW₂ hW₁₂ hW₂₁
  simp only [coglueClass, glueClass, cylinderMor_id]
  have key : ∀ {A₁ A₂ Q Q' P R R' : Cob (cobordismLaws C)} {i : A₁ ⟶ Q} {i' : Q ⟶ A₁}
      {w₁ : Q ⟶ P} {w₂ : P ⟶ Q'} {k : Q' ⟶ A₂} {w : A₁ ⟶ R} {m : R ⟶ R'} {m' : R' ⟶ R}
      {w' : R ⟶ A₂}, i' ≫ w ≫ w' = (w₁ ≫ w₂) ≫ k → i ≫ i' = 𝟙 A₁ → m ≫ m' = 𝟙 R →
      (i ≫ w₁ ≫ 𝟙 P) ≫ 𝟙 P ≫ w₂ ≫ k = (𝟙 A₁ ≫ w ≫ m) ≫ m' ≫ w' ≫ 𝟙 A₂ := by
    intro A₁ A₂ Q Q' P R R' i i' w₁ w₂ k w m m' w' h hi hm
    simp only [Category.id_comp, Category.comp_id, Category.assoc] at h ⊢
    rw [← h, reassoc_of% hi, reassoc_of% hm]
  exact key h (cylinderMor_id_comp_id (model S₁) Y₁ l₁) (cylinderMor_id_comp_id Y (model T) l)

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

omit [Limits.HasZeroMorphisms C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **Every field theory has exchange.** -/
theorem GraphTheory.hasExchange (Th : GraphTheory C) : Th.HasExchange := by
  intro S T U a b a₁ c₁ b₁ d₁ G G' A B hAa hAb hBa hBb hkeep hfun l p q p' q' e f hl x
  rw [Th.congrLab_space hl]
  have o : ∀ {x y : SimpleClass C}, x = y → x.out = y.out := congrArg SimpleClass.out
  have key : ∀ {L : U.index → SimpleClass C} (h : glueLab A p' q' (glueLab G' p q l) = L)
      (hUb : (L b₁).out = p.out) (hUd : (L d₁).out = q.out)
      (hU₂ : ∀ j, (L (B.keep j)).out = (glueLab G p' q' l j).out),
      coglueMor A (o (Labels.glueLab_fst A p' q' _)) (o (Labels.glueLab_snd A p' q' _))
            (fun j => o (Labels.glueLab_keep A p' q' _ j)) f ≫
          eqToHom (congrArg (labelObj U) h) ≫
          glueMor B (lS := fun i => (L i).out) (l := fun j => (glueLab G p' q' l j).out) hUb hUd
            hU₂ e =
        glueMor G' (o (Labels.glueLab_fst G' p q l)) (o (Labels.glueLab_snd G' p q l))
            (fun k => o (Labels.glueLab_keep G' p q l k)) e ≫
          coglueMor G (o (Labels.glueLab_fst G p' q' l)) (o (Labels.glueLab_snd G p' q' l))
            (fun k => o (Labels.glueLab_keep G p' q' l k)) f := by
    rintro _ rfl hUb hUd hU₂
    refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
    exact coglueMor_comp_glueMor hAa hAb hBa hBb hkeep hfun _ _ _ hUb hUd hU₂ _ _ _ _ _ _ e f
  have h := congrArg (fun φ => Th.functor.map φ x) (key hl (o (Labels.glueLab_fst B p q _))
    (o (Labels.glueLab_snd B p q _)) fun j => o (Labels.glueLab_keep B p q _ j))
  have m : ∀ {P Q R : Cob (cobordismLaws C)} (φ : P ⟶ Q) (ψ : Q ⟶ R) (y : Th.functor.obj P),
      Th.functor.map (φ ≫ ψ) y = Th.functor.map ψ (Th.functor.map φ y) := fun φ ψ y => by
    rw [Functor.map_comp]
    rfl
  exact (((m _ _ x).symm.trans h.symm).trans ((m _ _ x).trans (m _ _ _)))

end BordismPresentation.ModularFunctor

end
