/-
Bijectivity of the gluing maps of the field theory of a modular category.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.ExchangeMor
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Spanning
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.SphereIso

/-!
# The gluing maps of the field theory are bijective

In the field theory of a modular category gluing and then cutting along one circle is zero for
different classes and bijective for one, so the gluing maps of all classes are bijective together.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.coglueMap_glueMap_eq_zero`,
  `HasInvariantValue.bijective_coglueMap_glueMap`.
* `BordismPresentation.ModularFunctor.HasInvariantValue.bijective_toModule_glueMap`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory TensorCat
open DGGPR DGGPR.Spanning Function

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] (h : IsModular ℂ θ) {I : InvariantData θ}
  {D : ℂ} (hD : D ^ 2 = premodularDim ℂ θ) {Th : GraphTheory C} (hT : HasInvariantValue I D Th)
  (M : CGP.UnitBall.Model)

include h hD hT M

/-- **A gluing followed by the cutting for another class is zero.** -/
theorem HasInvariantValue.coglueMap_glueMap_eq_zero {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (l : T.index → TensorCat.SimpleClass C)
    {p q p' q' : TensorCat.SimpleClass C} (hp : p' ≠ p)
    (c : q.out ⊗ p.out ⟶ 𝟙_ C) (f : p'.outᘁ ⟶ q'.out) (x : Th.space S (glueLab G p q l)) :
    Th.coglueMap G l p' q' f (Th.glueMap G l p q c x) = 0 :=
  have := h.1.1
  have hθ : RespectsEval θ Th := hT.respectsEval (θ := θ) h
  GraphTheory.coglueMap_glueMap_eq_zero hθ (fun Q m => hT.sphereEquiv h hD M hθ Q m)
    Th.hasExchange G l hp c f x

/-- **A gluing followed by the cutting for the same class is bijective.** -/
theorem HasInvariantValue.bijective_coglueMap_glueMap {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (l : T.index → TensorCat.SimpleClass C) {p q : TensorCat.SimpleClass C}
    {c : q.out ⊗ p.out ⟶ 𝟙_ C} (hc : c ≠ 0) {f : p.outᘁ ⟶ q.out} (hf : f ≠ 0) :
    Bijective (Th.coglueMap G l p q f ∘ₗ Th.glueMap G l p q c) :=
  have := h.1.1
  have hθ : RespectsEval θ Th := hT.respectsEval (θ := θ) h
  GraphTheory.bijective_coglueMap_glueMap hθ (fun Q m => hT.sphereEquiv h hD M hθ Q m)
    Th.hasExchange (hT.hasSpanningGluings h hD) (hT.hasSeparatingCuttings h hD) G l hc hf

/-- **The gluing maps of all classes are bijective together.** -/
theorem HasInvariantValue.bijective_toModule_glueMap {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (l : T.index → TensorCat.SimpleClass C)
    (σ : TensorCat.SimpleClass C → TensorCat.SimpleClass C)
    (c : ∀ p : TensorCat.SimpleClass C, (σ p).out ⊗ p.out ⟶ 𝟙_ C) (hc : ∀ p, c p ≠ 0) :
    open Classical in
    Bijective (DirectSum.toModule ℂ (TensorCat.SimpleClass C) (Th.space T l) fun p =>
      Th.glueMap G l p (σ p) (c p)) :=
  have := h.1.1
  have hθ : RespectsEval θ Th := hT.respectsEval (θ := θ) h
  GraphTheory.bijective_toModule_glueMap hθ (fun Q m => hT.sphereEquiv h hD M hθ Q m)
    Th.hasExchange (hT.hasSpanningGluings h hD) (hT.hasSeparatingCuttings h hD) G l σ c hc

end BordismPresentation.ModularFunctor

end
