/-
The bimodule of a composite of flat tangles is a tensor product.
-/
import Canon.Lemmas.GradedModule.GradedBimoduleIso
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeBijective
import Canon.Published3.Khovanov.Contraction

/-!
# The contraction as an isomorphism of bimodules

For flat tangles `b` and `a` that can be composed, Khovanov identifies the bimodule `F(b a)` of the
composite with the tensor product of `F(b)` and `F(a)` over the arc algebra of the middle points.

## Main definitions

* `Published3.Khovanov.contractionIso hs h`: the isomorphism `F(b) ⊗ F(a) ≅ F(b a)`.
-/

open CategoryTheory TangleB RightGradedModuleCat KhovanovArc

namespace Published3.Khovanov

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s : (D₂.stack D₁).State} {i j l : ℤ}

/-- The map `ψ'` is bijective. -/
theorem contractionFun_bijective (hs : s = Fin.append s₂ s₁) :
    Function.Bijective (contractionFun hs) :=
  composeMap_lift_bijective hs _ (fun _ _ => rfl) _

/-- The canonical isomorphism `F(b) ⊗ F(a) ≅ F(b a)` of graded `Hᵏ`-`Hⁿ`-bimodules for the flat
tangles `b = D₂(s₂)` and `a = D₁(s₁)`, the tensor product being over `Hᵐ`: the map `ψ'` is
bijective.

See more: khovanov-functor-valued-tangles p.23
Convention: the source writes the isomorphism in the other direction; as for `ψ'`, the two factors may be shifted. -/
noncomputable def contractionIso (hs : s = Fin.append s₂ s₁) (h : i + j = l) :
    ((GradedBimodule.tensorOver (ArcAlgebra.grading k) (ArcAlgebra.grading m)
        (ArcAlgebra.grading n) ℤ).obj ((resolutionBimodule D₂ s₂).shift i)).obj
      ((resolutionBimodule D₁ s₁).shift j) ≅ (resolutionBimodule (D₂.stack D₁) s).shift l :=
  GradedBimodule.isoOfBijective (contraction hs h) (contractionFun_bijective hs)

end Published3.Khovanov
