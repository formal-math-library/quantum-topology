/-
The S-move of the theory.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Trace
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Main

/-!
# The S-move of the theory

The value of two linked solid tori is the trace of the loop between their coupons, divided by the
square root of the dimension.  With this value the S-move of the theory follows.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.sMove`: the S-move.
-/

open scoped ContDiff DirectSum
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {D : ℂ}
  {Th : GraphTheory C}

/-- **The S-move of the theory.** -/
theorem HasInvariantValue.sMove (h : IsModular ℂ θ)
    (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) {S T : ParametrizedSurface} (P : StandardSphere S 3)
    (G : Gluing S (P.order 1) (P.order 2) T)
    (ta tb : T.surface.carrier ≃ₜ T.surface.carrier)
    (hta : T.IsTwistAlong (seamCurve P G) ta) (htb : T.IsTwistAlong (segmentCurve P G) tb)
    (f : Morphism T T) (hf : f.IsRepresentedBy ((ta.trans tb).trans ta)) (hfw : f.weight = 0)
    (σ : TensorCat.SimpleClass C → TensorCat.SimpleClass C)
    (d : ∀ p : TensorCat.SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
    (l : T.index → TensorCat.SimpleClass C) (V p : TensorCat.SimpleClass C)
    (hs : [V.out, p.out, (σ p).out] = List.ofFn fun k =>
      (glueLab G p (σ p) (fun c => l (f.perm c)) (P.order k)).out)
    (ht : ∀ q, [V.out, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out)
    (u : 𝟙_ C ⟶ tensorWord [V.out, p.out, (σ p).out]) :
    Th.spaceMap f l (Th.glueMap G _ p (σ p) ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ)
        ((hT.sphereEquiv h hD M hθ P _).symm (u ≫ eqToHom (congrArg tensorWord hs)))) =
      ∑ q : TensorCat.SimpleClass C,
        Th.glueMap G l q (σ q) ((d q).inv ▷ q.out ≫ ε_ q.out (q.out)ᘁ)
          ((hT.sphereEquiv h hD M hθ P _).symm ((ribbonScalarDim ℂ θ q.out / D) •
            (u ≫ V.out ◁ p.out ◁ ((d p).inv ▷ 𝟙_ C) ≫ loopWord θ V.out p.out q.out ≫
              V.out ◁ q.out ◁ ((d q).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht q))))) :=
  have := h.1.1
  hT.sMove_of_value h hD M hθ P G ta tb hta htb f hf hfw σ d l V p hs ht
    (fun ι X _ hι hX p q u φ Y Y' W hW W' hW' =>
      hT.value_swap_eq_modTrace h M P G σ d l V ht ι X hι hX p q u φ Y Y' W hW W' hW') u

end BordismPresentation.ModularFunctor

end
