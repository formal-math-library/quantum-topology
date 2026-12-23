/-
The field of gluings in the other order of the modular functor of a field theory.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueSwap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Column

/-!
# The gluing maps with the circles in the other order

In a theory that respects evaluations of a ribbon category, the gluing map for the circles in
the other order is the gluing map of the pairing turned round by the braiding and the twist.

## Main results

* `BordismPresentation.ModularFunctor.GraphTheory.glueMap_swap`.
-/

open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR
open TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {S T : ParametrizedSurface} {a b : S.index}

omit [MonoidalLinear ℂ C] in
/-- **Gluing with the circles in the other order.** -/
theorem GraphTheory.glueMap_swap (Th : GraphTheory C) (h : RespectsEval θ Th)
    (hθ : TensorCat.IsRibbon θ) (G : Gluing S a b T) (G' : Gluing S b a T)
    (hbody : ∀ x ∈ S.body, G'.toFun x = G.toFun x) (hkeep : G'.keep = G.keep)
    (l : T.index → SimpleClass C) (p q : SimpleClass C) (c : p.out ⊗ q.out ⟶ 𝟙_ C)
    (hl : glueLab G p q l = glueLab G' q p l) (x : Th.space S (glueLab G p q l)) :
    Th.glueMap G' l q p c (congrLab (Th.space S) hl x) =
      Th.glueMap G l p q (θ.hom.app q.out ▷ p.out ≫ (β_ q.out p.out).hom ≫ c) x := by
  obtain ⟨R, Φ, K, -, hR, hK, hKc, hfix, hdet, hfig⟩ := exists_turned hθ (mate c)
  replace hfig := columnFigure_turned _ R Φ hK hKc hfix hfig
  rw [Th.congrLab_space hl x]
  have key : ∀ {L : S.index → SimpleClass C} (e : glueLab G p q l = L) (ha : (L a).out = p.out)
      (hb : (L b).out = q.out) (hj : ∀ j, (L (G.keep j)).out = (l j).out)
      (hj' : ∀ j, (L (G'.keep j)).out = (l j).out) (y : Th.space S (glueLab G p q l)),
      Th.functor.map (glueMor G' (lS := fun i => (L i).out) hb ha hj' c)
          (Th.functor.map (eqToHom (congrArg (labelObj S) e)) y) =
        Th.glueMap G l p q (θ.hom.app q.out ▷ p.out ≫ (β_ q.out p.out).hom ≫ c) y := by
    rintro _ rfl ha hb hj hj' y
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    exact h.map_glueMor_swap G G' hbody hkeep ha hb hj hj' c (eval_turnedExpr θ c hR) Φ hK hKc
      hfix hdet hfig y
  exact key hl (congrArg SimpleClass.out (Labels.glueLab_snd G' q p l))
    (congrArg SimpleClass.out (Labels.glueLab_fst G' q p l))
    (fun j => congrArg SimpleClass.out (hkeep ▸ Labels.glueLab_keep G' q p l j))
    (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G' q p l j)) x

end BordismPresentation.ModularFunctor

end
