import Canon.StatementNotions.WebsterWilliamson.WeilSystem
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The category of projective systems with a Frobenius isomorphism is linear
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

instance : (frobeniusPullback S F R).Linear R where

/-- The projective systems of sheaves of modules over a ring `R` with a Frobenius isomorphism form
an `R`-linear category. -/
instance : Linear R (WeilSystem S F R) where
  homModule V W := fast_instance%
    let _ : SMul R (V ⟶ W) := ⟨fun r f ↦ ObjectProperty.homMk ⟨r • f.hom.f, by
      rw [Functor.map_smul, Linear.smul_comp, f.hom.h, Linear.comp_smul]⟩⟩
    Function.Injective.module R (⟨⟨fun f ↦ f.hom.f, rfl⟩, fun _ _ ↦ rfl⟩ : (V ⟶ W) →+ _)
      (fun _ _ h ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext h)) fun _ _ ↦ rfl
  smul_comp _ _ _ _ _ _ :=
    ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (Linear.smul_comp ..))
  comp_smul _ _ _ _ _ _ :=
    ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (Linear.comp_smul ..))

end WebsterWilliamson
