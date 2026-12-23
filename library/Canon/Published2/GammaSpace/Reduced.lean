import Canon.CobordismProgram.DeloopingSpectrum

/-!
# The quotient map to the reduced Γ-space

A Γ-space is reduced when its value at `⟨0⟩` is a point. Every functor `A` from `Γ` to simplicial
sets has a universal reduced quotient, in which the image of `A⟨0⟩` in each `A⟨m⟩` is collapsed to a
base point.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.GammaSpace

/-- The quotient map from a Γ-space `A` to its reduced Γ-space. At `⟨m⟩` it collapses the image of
`A⟨0⟩` in `A⟨m⟩` to the base point.

See more: standard textbooks
Convention: the reduced Γ-space of the empty one is a point. -/
def toReduced (A : SegalGamma ⥤ SSet.{u}) : A ⟶ CobordismProgram.reducedGamma A where
  app m :=
    { app k := ↾fun x ↦ Quot.mk _ (some x)
      naturality k l θ := ConcreteCategory.hom_ext _ _ fun x ↦
        congrArg (fun y ↦ Quot.mk _ (some y)) (ConcreteCategory.congr_hom
          (show (A.obj m).map θ = (A.map (𝟙 m)).app k ≫ (A.obj m).map θ by simp) x) }
  naturality m p f := NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (fun y ↦ Quot.mk _ (some y)) (ConcreteCategory.congr_hom
      (show (A.map f).app k = (A.map f).app k ≫ (A.obj p).map (𝟙 k) by simp) x))

end Published2.GammaSpace
